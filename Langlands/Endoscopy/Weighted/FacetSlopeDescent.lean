import Langlands.Endoscopy.Weighted.FacetSlopeWeights
import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.Endoscopy.Weighted.FacetQuotients
import Langlands.Endoscopy.Weighted.FacetIndexBounds

/-! # Descending slope projections and normalized coroot samples -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Iwahori

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie
open FixesRational

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] Facet.affineBaseChange Facet.relationsFinite Facet.rootsFinite

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {v p : ToralPoint D ℚ} {d e s : ℚ}
  {W : Words I} {N : ℕ}

local notation "Ω" => SeparableClosure F
local notation "𝔤" => Additive (lieKernel C.G Ω)
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

variable {t : Transport R k} {f : C.Coordinates} {τ : TameOperator k}

/-- Realization of a rational depth class on the geometric quotient. -/
def embed (f : C.Coordinates) (v : ToralPoint D ℚ) (d : ℚ) : f.lattice v d →+ Layer C v d :=
  AddMonoidHom.mk' (fun X => reduce C v d ⟨_,(f.splitBound_iff v d X.val).mpr X.property⟩) (by
    intro X Y
    rw [← map_add]
    exact congrArg (reduce C v d) (Subtype.ext
      (map_add (lieKernelMapLinear C.G (Algebra.ofId F Ω)) X.val Y.val)))

lemma embed_zero (X : f.lattice v d) : embed f v d X = 0 ↔ f.leading v d X = 0 := by
  change reduce C v d ⟨_,(f.splitBound_iff v d X.val).mpr X.property⟩ = 0 ↔ _
  rw [reduce_zero_iff,f.leading_zero_iff]
  constructor
  · rintro ⟨e,he,hX⟩
    apply f.lattice_add_le_strict (sub_pos.mpr he)
    rw [show d+(e-d) = e by ring]
    exact (f.splitBound_iff v e _).mp hX
  · intro h
    obtain ⟨δ,hδ,hX⟩ := f.exists_lattice_of_mem_strict h
    exact ⟨d+δ,lt_add_of_pos_right _ hδ,(f.splitBound_iff _ _ _).mpr hX⟩

lemma embed_equal {X Y : f.lattice v d} (h : f.leading v d X = f.leading v d Y) :
    embed f v d X = embed f v d Y := by
  rw [← sub_eq_zero,← map_sub,embed_zero,map_sub,h,sub_self]

lemma embed_action {g : rationalPoints C.G} (hg : g ∈ C.fixer v) (X : f.lattice v d) :
    embed f v d ⟨g • X.val,f.smul_mem_lattice hg X.property⟩ = onLayer hg d (embed f v d X) :=
  congrArg (reduce C v d) (Subtype.ext (C.extend_smul g X.val))

/-- Geometric representatives with fixed coordinates are rational. -/
lemma exists_lattice (f : C.Coordinates) {X : 𝔤} (hX : C.splitBound v d X)
    (hfix : ∀ σ : Gal(Ω/F), σ • X = X) :
    ∃ Y : f.lattice v d, (GeometricLie.extend Ω C.G Y.val).val = X := by
  obtain ⟨Y,hY⟩ := (GeometricLie.fixedEquiv Ω C.G).surjective ⟨X,hfix⟩
  have he : (GeometricLie.extend Ω C.G Y).val = X := congrArg Subtype.val hY
  exact ⟨⟨Y,(f.splitBound_iff _ _ _).mp (by rw [he]; exact hX)⟩,he⟩

lemma smul_mask (ht : C.Realizes t) {σ : Gal(SeparableClosure F/F)} (hσ : τ.RealizedBy B σ) {S T : Set (Option R)}
    (h0 : none ∈ S ↔ none ∈ T) (h : ∀ a : R, some a ∈ S ↔ some (t.index τ a) ∈ T)
    (X : 𝔤) : σ • mask C S X = mask C T (σ • X) := by
  classical
  choose c _ hc using ht.root_multiplier hσ
  obtain ⟨⟨U,z⟩,rfl⟩ := C.expand.surjective X
  have he (U : ToralPoint D Ω) (z : R → Ω) (A : Set (Option R)) :
      mask C A (C.expand (U,z)) = C.expand
        (if none ∈ A then U else 0,fun b => if some b ∈ A then z b else 0) := by
    apply C.expand.symm.injective
    simp [mask_apply,Set.indicator]
  rw [he,C.smul_expand ht hσ c hc,C.smul_expand ht hσ c hc,he]
  apply congrArg C.expand
  apply Prod.ext
  · by_cases hT : none ∈ T
    · simp [h0,hT]
    · simp [h0,hT,changePoint,weylPoint]
  · funext b
    obtain ⟨a,rfl⟩ := (t.index τ).surjective b
    by_cases ha : some a ∈ S <;> simp [← h a,ha]

lemma smul_ad (C : Chart R P) (g : rationalPoints C.G) (σ : Gal(Ω/F)) (X : Additive (lieKernel C.G Ω)) :
    σ • C.geometricAdjoint g X = C.geometricAdjoint g (σ • X) := by
  change σ • adjoint C.G Ω (Lie.affineMap C.G (Algebra.ofId F Ω)
    (AffineWeil.sectionsCoeffEquiv F C.G g)) X = _
  rw [PositionDescent.smul_adjoint,PositionDescent.smul_rational]
  rfl

omit [Finite k] in
lemma slope_index (hv : t.Position v) (hp : t.Position p) (τ : TameOperator k) (a : R) :
    slope v p (some (t.index τ a)) = slope v p (some a) := by
  simp only [slope,coordShift]
  linarith [hv τ a,hp τ a]

lemma smul_coroot (ht : C.Realizes t) {σ : Gal(SeparableClosure F/F)} (hσ : τ.RealizedBy B σ) (a : R) :
    σ • C.expand (toralCoroot Ω a,0) = C.expand (toralCoroot Ω (t.index τ a),0) := by
  choose c _ hc using ht.root_multiplier hσ
  rw [C.smul_expand ht hσ c hc,ht.changePoint_toralCoroot]
  simp
  rfl

/-- Lift the component used in the coroot test before passing to the quotient. -/
def entry (C : Chart R P) (v p : ToralPoint D ℚ) (g : rationalPoints C.G) (a : R) :=
  mask C {some a} (C.geometricAdjoint g (mask C {i | slope v p i = 0}
    (C.geometricAdjoint g⁻¹ (C.expand (toralCoroot Ω a,0)))))

lemma entry_bound {g : rationalPoints C.G} (hg : g ∈ C.fixer v) (a : R) :
    C.splitBound v 0 (entry C v p g a) :=
  bound_mask _ (adjoint_bound hg (bound_mask _ (adjoint_bound ((C.fixer v).inv_mem hg)
    (bound_coroot C v a))))

lemma entry_reduce {g : rationalPoints C.G} (hg : g ∈ C.fixer v) (hgp : g ∈ C.fixer p) (a : R) :
    reduce C v 0 ⟨entry C v p g a,entry_bound hg a⟩ = sample hg hgp a := rfl

lemma entry_smul (ht : C.Realizes t) (hv : t.Position v) (hp : t.Position p)
    {σ : Gal(SeparableClosure F/F)} (hσ : τ.RealizedBy B σ) (g : rationalPoints C.G) (a : R) :
    σ • entry C v p g a = entry C v p g (t.index τ a) := by
  unfold entry
  rw [smul_mask ht hσ (T := {some (t.index τ a)}) (by simp) (by simp),smul_ad,
    smul_mask ht hσ (T := {i | slope v p i = 0}) Iff.rfl (by simp [slope_index hv hp]),
    smul_ad,smul_coroot ht hσ]

/-- The sum of the selected components is rational and supported on positive slopes. -/
lemma exists_data (f : C.Coordinates) (ht : C.Realizes t) (hv : t.Position v) (hp : t.Position p)
    {g : rationalPoints C.G} (hg : g ∈ C.fixer v) (hgp : g ∈ C.fixer p) :
    ∃ X : f.lattice v 0, f.leading v 0 X ∈ part t v (toward v p R) ∧
      ∀ a : R, 0 < slope v p (some a) → component C v 0 (some a) (embed f v 0 X) = sample hg hgp a := by
  classical
  let V : R → 𝔤 := fun a => if 0 < slope v p (some a) then entry C v p g a else 0
  have hb (a : R) : C.splitBound v 0 (V a) := by
    unfold V
    split
    · exact entry_bound hg a
    · exact splitBound_zero _ _ _
  have hfix (σ : Gal(Ω/F)) : σ • ∑ a : R, V a = ∑ a : R, V a := by
    obtain ⟨τ,hσ⟩ := WeightImage.exists_realizedBy B σ
    change lieKernelMapLinear C.G σ.toAlgHom (∑ a : R, V a) = ∑ a : R, V a
    rw [map_sum,← Equiv.sum_comp (t.index τ) V]
    refine Finset.sum_congr rfl fun a _ => ?_
    change σ • V a = V (t.index τ a)
    simp only [V,slope_index hv hp]
    split_ifs
    · exact entry_smul ht hv hp hσ g a
    · exact map_zero (lieKernelMapLinear C.G σ.toAlgHom)
  obtain ⟨X,hX⟩ := exists_lattice f (splitBound_sum C v Finset.univ (fun a _ => hb a)) hfix
  have hco := congrArg C.expand.symm ((f.spec X.val).trans hX)
  rw [LinearEquiv.symm_apply_apply,map_sum] at hco
  have zeroT : (f.coords X.val).1 = 0 := by
    apply LinearMap.ext
    intro χ
    apply Subtype.ext
    have he := LinearMap.congr_fun (congrArg Prod.fst hco) χ
    rw [Prod.fst_sum] at he
    have ht0 (a : R) : (C.expand.symm (V a)).1 = 0 := by
      unfold V
      split <;> simp [entry,mask_apply,Set.indicator]
    rw [Finset.sum_eq_zero (fun a _ => ht0 a)] at he
    exact he
  have zeroR (a : R) (ha : ¬ 0 < slope v p (some a)) : (f.coords X.val).2 a = 0 := by
    apply Subtype.ext
    have he := congrFun (congrArg Prod.snd hco) a
    rw [Prod.snd_sum,Finset.sum_apply] at he
    refine he.trans (Finset.sum_eq_zero fun b _ => ?_)
    by_cases hab : a = b
    · subst b
      simp [V,ha]
    · unfold V
      split <;> simp [entry,mask_apply,Set.indicator,hab]
  refine ⟨X,⟨(ht.leading_range 0 hv f).le ⟨X,rfl⟩,?_,?_⟩,?_⟩
  · apply LinearMap.ext
    intro χ
    change P.graded.reduce 0 (f.toralPiece v 0 X χ) = 0
    rw [show f.toralPiece v 0 X χ = 0 from Subtype.ext (LinearMap.congr_fun zeroT χ),map_zero]
  · intro a hne
    by_contra ha
    have hz := zeroR a (by simpa [toward,slope,coordShift] using ha)
    apply hne
    change P.graded.reduce _ ⟨_,X.property.2 a⟩ = 0
    exact (congrArg _ (show (⟨_,X.property.2 a⟩ : P.graded.piece (rootDepth v 0 a)) = 0 from
      Subtype.ext hz)).trans (map_zero _)
  · intro a ha
    have hm : mask C {some a} (GeometricLie.extend Ω C.G X.val).val = entry C v p g a := by
      rw [hX,map_sum,Finset.sum_eq_single a]
      · simp [V,ha,entry,mask_inter]
      · intro b _ hba
        unfold V
        split
        · unfold entry
          rw [mask_inter,show ({some a} : Set (Option R)) ∩ {some b} = ∅ by
            ext i; by_cases hi : i = some a <;> simp [hi,hba.symm],mask_empty]
        · exact map_zero _
      · simp
    rw [← entry_reduce]
    exact congrArg (reduce C v 0) (Subtype.ext hm)

end Langlands.Endoscopy.Weighted.Facet.Iwahori
