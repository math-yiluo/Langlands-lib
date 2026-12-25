import Langlands.Endoscopy.CoTempered.ChartCatalog
import Langlands.Endoscopy.CoTempered.StarCatalogProof
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof
import Langlands.Endoscopy.Parameter.ConjugateDualityPairing
import Langlands.Weil.Representation.OperationClosureProof
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity
import Langlands.Representation.Category.SubrepresentationRange

/-! # Comparison of catalog characters and duality across all ranks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure Langlands.Weil.Local Matrix
open Langlands.Weil.FiniteIndexRestrictionSemisimplicity

universe u t v k i g r o
namespace ChartCatalog

private theorem semisimple_comp {Γ : Type t} [Group Γ] {Δ : Type u} [Group Δ]
    {n : ℕ} (R : Representation ℂ Δ (Fin n → ℂ)) (f : Γ ≃* Δ)
    (h : R.IsSemisimpleRepresentation) :
    Representation.IsSemisimpleRepresentation (R.comp f.toMonoidHom) := by
  apply (isSemisimpleRepresentation_iff_of_range_eq R _ ?_).mp h
  ext A
  exact ⟨fun ⟨w,hw⟩ => ⟨f.symm w, by change R (f (f.symm w)) = A; rwa [f.apply_symm_apply]⟩,
    fun ⟨z,hz⟩ => ⟨f z,hz⟩⟩

private theorem pairing {Γ : Type t} [Group Γ] {n : ℕ} (D : ConjugationData Γ)
    (ρ : Γ →* ComplexGL n) (hs : (matrixObject ρ).representation.IsSemisimpleRepresentation)
    (h : ∀ z, trace (ρ z).val = trace (ρ ((D.c z)⁻¹)).val) :
    ∃ T, IsInvariantPairing D ρ T := by
  let R : Representation ℂ Γ (Fin n → ℂ) := (matrixObject ρ).representation
  let S : Representation ℂ Γ (Fin n → ℂ) := R.comp D.c.toMonoidHom
  have hchar : S.character = R.dual.character := by
    funext z
    rw [Representation.char_dual]
    change LinearMap.trace ℂ _ (toLin' (ρ (D.c z)).val) = LinearMap.trace ℂ _ (toLin' (ρ z⁻¹).val)
    rw [trace_toLin'_eq, trace_toLin'_eq, h z⁻¹, map_inv D.c, inv_inv]
  obtain ⟨e⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    (semisimple_comp R D.c hs) ((Langlands.Weil.OperationClosure.semisimple_dual_iff R).mpr hs) hchar
  let T : LinearMap.BilinForm ℂ (Fin n → ℂ) := e.toLinearEquiv.toLinearMap
  refine ⟨T, (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot (B := T)).mpr
    (LinearMap.ker_eq_bot.mpr e.toLinearEquiv.injective), ?_⟩
  intro z x y
  change T (S z x) (R z y) = T x y
  have he : T (S z x) = R.dual z (T x) := LinearMap.congr_fun (e.isIntertwining' z) x
  rw [he]
  change T x (R z⁻¹ (R z y)) = T x y
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {c : Option (QuadraticWeilLift F E)}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {C : BlockParameters B c}
    {base : V ≃ₜ* localWeilGroup F}

/-- The two choices of conjugation differ by an inner automorphism of the
Weil subgroup. -/
private theorem compare_action (G : Index (Quadratic V))
    (e : G.Weil ≃* ↥(weilSubgroup F E)) (agree : ∀ w, (e w).val = base (ground G w))
    (ext : G.extension = none ↔ c = none) :
    ∃ u : G.Weil, ∀ w : G.Weil,
      e (u⁻¹ * ((familyConj G).c ((w,1),1)).1.1 * u) = blockAction c (e w) := by
  cases G with
  | oddSO n | sp n | evenO n _ _ =>
    rw [ext.mp rfl]
    exact ⟨1, fun w => by rw [inv_one, one_mul, mul_one]; rfl⟩
  | unitary q n =>
    obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp (mt ext.mpr (by simp [Index.extension]))
    rw [hs]
    let z := q.property.2.1.choose
    have hmove (w : q.val.ker) : (e w).val = base w.val := agree w
    have hout : base z ∉ weilSubgroup F E := by
      intro hz
      obtain ⟨w,hw⟩ := e.surjective ⟨base z,hz⟩
      have he : w.val = z := base.injective ((hmove w).symm.trans (congrArg Subtype.val hw))
      exact q.property.2.1.choose_spec (show q.val z = 1 by rw [← he]; exact w.property)
    let s₀ : QuadraticWeilLift F E := ⟨s.degree,base z,hout⟩
    obtain ⟨a,ha⟩ := s₀.exists_translate s
    obtain ⟨u,hu⟩ := e.surjective a
    refine ⟨u,fun w => ?_⟩
    change e (u⁻¹ * ((quadraticAction q).c ((w,1),1)).1.1 * u) = s.action (e w)
    rw [map_mul, map_mul, map_inv, hu, ← ha, s₀.translate_action]
    congr 2
    apply Subtype.ext
    rw [hmove, QuadraticWeilLift.action_val, hmove]
    change base ((MulAut.conjNormal z).symm w).val = (base z)⁻¹ * base w.val * base z
    rw [MulAut.conjNormal_symm_apply, map_mul, map_mul, map_inv]

variable (M : B.BlockModels C.rep)

set_option maxHeartbeats 900000 in
private theorem dual (ext : K = none ↔ c = none) (agree : CommonGround M base)
    (G : Index (Quadratic V)) (e : G.extension = K) (b : B.C.Block)
    (hb : B.C.dualConj b = b) : IsConjugateSelfDual (familyConj G) (B.block G e b).val := by
  let f := ((M.weil G e).prodCongr (MulEquiv.refl SL₂)).prodCongr (MulEquiv.refl SL₂)
  let ρ := (C.rep b).val.comp f.toMonoidHom
  obtain ⟨u,hu⟩ := compare_action G (M.weil G e) (agree G e) (by rw [e]; exact ext)
  have hd (z) : trace (ρ z).val = trace (ρ (((familyConj G).c z)⁻¹)).val := by
    rcases z with ⟨⟨w,d⟩,a⟩
    have h := C.dual b (M.weil G e w) d a
    rw [hb, ← hu] at h
    refine h.trans ?_
    let y : ASource nonarchimedean G.Weil := ((u,1),1)
    let z := ((w,d),a)
    have hz : (familyConj G).c z = ((((familyConj G).c ((w,1),1)).1.1,d),a) := by
      dsimp only [z]
      cases G <;> rfl
    have hy : trace (ρ (y⁻¹ * ((familyConj G).c z)⁻¹ * y)).val =
        trace (ρ ((familyConj G).c z)⁻¹).val := by
      rw [map_mul, map_mul, map_inv]
      exact Matrix.trace_units_conj' (ρ y) _
    apply Eq.trans _ hy
    rw [hz, ← map_inv (M.weil G e)]
    change trace (ρ (((u⁻¹ * _ * u)⁻¹,d⁻¹),a⁻¹)).val = _
    simp [y, mul_assoc]
  obtain ⟨T,hT,hform⟩ := pairing (familyConj G) ρ
    (semisimple_comp _ f ((completeReducibility F E _).2 (C.rep b))) hd
  obtain ⟨A,hA⟩ := M.compare G e b
  have pull (z : ASource nonarchimedean G.Weil) (x : Fin (B.C.dim b) → ℂ) :
      A (((B.block G e b).val z).val *ᵥ x) = (ρ z).val *ᵥ A x := by
    rcases z with ⟨⟨w,d⟩,a⟩
    change A _ = toLin' ((C.rep b).val ((M.weil G e w,d),a)).val (A x)
    rw [hA, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  apply (conjugateDualityPairing _ _ _ _).mpr
  refine ⟨LinearMap.BilinForm.congr A.symm T, hT.congr A.symm, ?_⟩
  intro z x y
  change T (A (((B.block G e b).val ((familyConj G).c z)).val *ᵥ x))
    (A (((B.block G e b).val z).val *ᵥ y)) = T (A x) (A y)
  rw [pull, pull, hform]

private theorem toCommon (G : Index (Quadratic V)) (e : G.extension = K)
    (b : B.C.Block) (w : G.Weil) (d a : SL₂) :
    trace ((B.block G e b).val ((w,d),a)).val =
      trace ((C.rep b).val ((M.weil G e w,d),a)).val := by
  simpa only [MulEquiv.symm_apply_apply] using M.trace G e b (M.weil G e w) d a

private theorem stable (agree : CommonGround M base)
    (G : Index (Quadratic V)) (e : G.extension = K) (n : ℕ) (b : B.C.Block) z :
    trace ((B.block (enlarge G n) ((enlarge_field G n).trans e) b).val
      (enlargeSource G n z)).val = trace ((B.block G e b).val z).val := by
  let h := (enlarge_field G n).trans e
  let y := enlargeSource G n z
  have hw : M.weil (enlarge G n) h y.1.1 = M.weil G e z.1.1 := by
    apply Subtype.ext
    rw [agree, agree]
    cases G <;> rfl
  have hd : y.1.2 = z.1.2 := by cases G <;> rfl
  have ha : y.2 = z.2 := by cases G <;> rfl
  refine (toCommon M (enlarge G n) h b y.1.1 y.1.2 y.2).trans ?_
  rw [hw, hd, ha]
  exact (toCommon M G e b z.1.1 z.1.2 z.2).symm

end ChartCatalog
open ChartCatalog

/-- The trace catalog and the catalog conditions at every index follow from
`StarCatalogStatement` and the comparisons of this file. -/
theorem chartCatalogOf (star : StarCatalogStatement.{t,v,k,i,g,r,o,u}) :
    ChartCatalogStatement.{u,t,v,k,i,g,r,o} := by
  intro p _ F E c V _ _ K B A C M base ext agree sign
  have h : GroundCompatible M := by
    intro x y w w'
    rw [← base.injective.eq_iff, ← agree x.G x.field_eq w, ← agree y.G y.field_eq w']
    exact Subtype.val_injective.eq_iff
  obtain ⟨cat,ind⟩ := star A M h
  refine ⟨cat, ?_, stable M agree, dual M ext agree, ?_⟩
  · intro G e
    rw [linearIndependent_iff']
    intro S a ha
    apply linearIndependent_iff'.mp (ind A.base) S a
    funext ⟨⟨w,d⟩,z⟩
    have t := congrFun ha (((M.weil G e).symm (M.weil A.base.G A.base.field_eq w),d),z)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at t ⊢
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) t
    rw [toCommon M, M.trace]
  · intro x y same par b
    rcases le_total y.G.degree x.G.degree with h|h
    · exact sign x y ⟨same, (x.G.degree - y.G.degree) / 2, by omega⟩ b
    · have rev : y.G.SameFamily x.G := by
        cases hx : x.G <;> cases hy : y.G <;> simp_all [Index.SameFamily]
      exact (sign y x ⟨rev, (y.G.degree - x.G.degree) / 2, by omega⟩ b).symm

/-- Block characters recognize labels across all ranks of a family, and the
catalog conditions hold at every index with the given extension. -/
theorem chartCatalog : ChartCatalogStatement.{u,t,v,k,i,g,r,o} :=
  chartCatalogOf starCatalog.{t,v,k,i,g,r,o,u}

end Langlands.Endoscopy.CoTempered
