import Langlands.Endoscopy.Weighted.FacetSplitAutomorphism
import Mathlib.Algebra.Category.Grp.Injective
import Langlands.Endoscopy.Weighted.FacetProjectionProof

/-! # Torus points from multiplicative root relations -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

section RootCharacter

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N]

/-- A function on the roots that is additive on root sums and odd under negation is the
restriction of an additive map on the whole lattice, when the target is divisible. -/
theorem exists_addMonoidHom_root_eq {A : Type*} [AddCommGroup A] [DivisibleBy A ℤ]
    (P : RootPairing ι ℤ M N) [P.IsCrystallographic] (b : P.Base) (f : ι → A)
    (hneg : ∀ i, f (P.reflectionPerm i i) = -f i)
    (hadd : ∀ i j k, P.root k = P.root i + P.root j → f k = f i + f j) :
    ∃ φ : M →+ A, ∀ i, φ (P.root i) = f i := by
  let ψ : P.rootSpan ℤ →ₗ[ℤ] A := b.toWeightBasisInt.constr ℤ fun j => f j
  have hψ : ∀ i, ψ (P.rootSpanMem ℤ i) = f i := by
    intro i
    refine b.induction_add i (p := fun i => ψ (P.rootSpanMem ℤ i) = f i) ?_ ?_ ?_
    · intro i hi
      have e : P.rootSpanMem ℤ (P.reflectionPerm i i) = -P.rootSpanMem ℤ i := by
        apply Subtype.ext
        simp [RootPairing.rootSpanMem, RootPairing.root_reflectionPerm]
      rw [e, map_neg, hi, hneg]
    · intro j hj
      have e : P.rootSpanMem ℤ j = b.toWeightBasisInt ⟨j, hj⟩ := by
        apply Subtype.ext
        rw [RootPairing.Base.coe_toWeightBasisInt_apply]
      rw [e, Module.Basis.constr_basis]
    · intro i j k hk hi hj
      have e : P.rootSpanMem ℤ k = P.rootSpanMem ℤ i + P.rootSpanMem ℤ j := by
        apply Subtype.ext
        exact hk
      have hj' : ψ (P.rootSpanMem ℤ j) = f j := by
        have e' : P.rootSpanMem ℤ j = b.toWeightBasisInt ⟨j, hj⟩ := by
          apply Subtype.ext
          rw [RootPairing.Base.coe_toWeightBasisInt_apply]
        rw [e', Module.Basis.constr_basis]
      rw [e, map_add, hi, hj', hadd i j k hk]
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible (A := A)).extension_property_addMonoidHom
    (P.rootSpan ℤ).subtype.toAddMonoidHom Subtype.val_injective ψ.toAddMonoidHom
  refine ⟨φ, fun i => ?_⟩
  have h := congrArg (fun g => g (P.rootSpanMem ℤ i)) hφ
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe] at h
  rw [← hψ i, ← h]
  rfl

end RootCharacter

section Divisible

variable (L : Type*) [Field L] [IsAlgClosed L]

theorem exists_units_zpow_eq (u : Lˣ) {n : ℤ} (hn : n ≠ 0) : ∃ v : Lˣ, v ^ n = u := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : L) (Int.natAbs_pos.mpr hn)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (Int.natAbs_pos.mpr hn).ne'] at hz
    exact u.ne_zero hz.symm
  have hv : Units.mk0 z hz0 ^ n.natAbs = u := Units.ext (by simpa using hz)
  rcases Int.natAbs_eq n with h | h
  · exact ⟨Units.mk0 z hz0, by rw [h, zpow_natCast, hv]⟩
  · exact ⟨(Units.mk0 z hz0)⁻¹, by rw [h, zpow_neg, inv_zpow, inv_inv, zpow_natCast, hv]⟩

/-- The multiplicative group of an algebraically closed field is divisible. -/
abbrev unitsDivisibleBy : DivisibleBy (Additive Lˣ) ℤ where
  div a n := if h : n = 0 then 0 else
    Additive.ofMul (Classical.choose (exists_units_zpow_eq L a.toMul h))
  div_zero a := dite_eq_left rfl
  div_cancel {n} a h := by
    rw [dite_eq_right h]
    change Additive.ofMul ((Classical.choose (exists_units_zpow_eq L a.toMul h)) ^ n) = a
    rw [Classical.choose_spec (exists_units_zpow_eq L a.toMul h)]
    rfl

end Divisible

section Injective

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj

universe v

variable {K : Type v} [Field K]

/-- The Lie map of an isomorphism of group schemes is injective. -/
theorem targetMapLinear_iso_injective {H H' : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] [IsAffineHom H'.X.hom] (f : H ≅ H') (A : Type v) [CommRing A]
    [Algebra K A] : Function.Injective (Lie.targetMapLinear f.hom A) := by
  intro X Y h
  have h' := congrArg (fun Z => Lie.targetMap f.inv A (Additive.toMul Z)) h
  change Lie.targetMap f.inv A (Lie.targetMap f.hom A X.toMul) =
    Lie.targetMap f.inv A (Lie.targetMap f.hom A Y.toMul) at h'
  rw [← targetMap_comp', ← targetMap_comp', f.hom_inv_id] at h'
  apply Additive.toMul.injective
  apply Subtype.ext
  have h'' := congrArg Subtype.val h'
  change X.toMul.val ≫ (𝟙 H : H ⟶ H).hom.hom = Y.toMul.val ≫ (𝟙 H : H ⟶ H).hom.hom at h''
  simpa using h''

/-- The adjoint action of a point is injective. -/
theorem adjoint_injective {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (A : Type v) [CommRing A] [Algebra K A] (g : Lie.AffinePoints G A) :
    Function.Injective (adjoint G A g) := by
  have e : ∀ Z, adjoint G A g⁻¹ (adjoint G A g Z) = Z := fun Z => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  intro X Y h
  rw [← e X, ← e Y, h]

end Injective

section SplitSide

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

universe i x y r

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance splitCharacterAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

local instance splitCharacterFiniteTypeBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType (extG G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

local instance splitCharacterRootsFinite : Fintype R := Fintype.ofFinite R

/-- The coroot of a root as a toral point: `χ ↦ ⟨χ, a^∨⟩`. -/
def corootPoint (a : R) : ToralPoint D kbar :=
  (Algebra.linearMap ℤ kbar).comp (D.datum.toLinearMap.flip (D.datum.coroot a))

theorem corootPoint_comp (w : D.X ≃ₗ[ℤ] D.X) (e : R ≃ R)
    (hcoroot : ∀ (a : R) (χ : D.X), D.datum.toLinearMap (w χ) (D.datum.coroot (e a)) =
      D.datum.toLinearMap χ (D.datum.coroot a)) (a : R) :
    (corootPoint (k := k) a).comp w.symm.toLinearMap = corootPoint (e a) := by
  refine LinearMap.ext fun χ => ?_
  simp only [corootPoint, LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_coe,
    Algebra.linearMap_apply]
  rw [← hcoroot a (w.symm χ), LinearEquiv.apply_symm_apply]

namespace SplitChart

variable (S : SplitChart R k)

/-- The toral vector of the coroot of `a` in the Lie algebra of the base change. -/
def corootVector (a : R) : Additive (lieKernel (extG S.G) kbar) :=
  (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand (corootPoint a, 0))

/-- `lift ϑ ∘ Ad n` on the toral part: the toral coordinates are moved by the weight. -/
theorem lift_adjoint_expand_toral (w : D.X ≃ₗ[ℤ] D.X)
    (ϑ : S.p.toSplitPinning.basedRootDatumAut)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of kbar))) ⟶ (extG S.G).X}
    {σ : S.p.toSplitPinning.torus ≅ S.p.toSplitPinning.torus}
    (hn : IsNormalizingPoint S.p.toSplitPinning.inclusion n σ)
    (hE : ∀ χ, ϑ.val.weightEquiv (characterAut σ χ) = S.L.conjugate w χ)
    (X : ToralPoint D kbar) :
    Lie.targetMapLinear (S.p.toSplitPinning.basedRootDatumAutLift ϑ).asIso.hom kbar
        (adjoint (extG S.G) kbar (CameralValues.basePointAt n kbar)
          ((Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand (X, 0)))) =
      (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm
        (S.expand (X.comp w.symm.toLinearMap, 0)) := by
  obtain ⟨ξ, hξ, hX⟩ := S.toral X
  obtain ⟨ξ', hξ', hX'⟩ := S.toral (X.comp w.symm.toLinearMap)
  have hy : ∀ χ, S.L.coordinates (X.comp w.symm.toLinearMap)
      (toralLinear kbar (S.L.conjugate w χ)) = S.L.coordinates X (toralLinear kbar χ) := by
    intro χ
    obtain ⟨ψ, rfl⟩ := S.L.weight.surjective χ
    rw [S.L.conjugate_apply, LeviCoordinates.coordinates_apply,
      LeviCoordinates.coordinates_apply]
    simp
  have hξξ' := isToralTangent_injective S.p.toSplitPinning
    (isToralTangent_lift_conj S.p.toSplitPinning ϑ σ _ hE hξ hy) hξ'
  rw [hX, hX', LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    ← CameralValues.toralVector_targetMap hn, lift_toralVector, hξξ']

/-- `lift ϑ ∘ Ad n` carries the coroot vector of `a` to that of `e a`. -/
theorem lift_adjoint_corootVector {w : D.X ≃ₗ[ℤ] D.X} (e : R ≃ R)
    (hcoroot : ∀ (a : R) (χ : D.X), D.datum.toLinearMap (w χ) (D.datum.coroot (e a)) =
      D.datum.toLinearMap χ (D.datum.coroot a))
    (ϑ : S.p.toSplitPinning.basedRootDatumAut)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of kbar))) ⟶ (extG S.G).X}
    {σ : S.p.toSplitPinning.torus ≅ S.p.toSplitPinning.torus}
    (hn : IsNormalizingPoint S.p.toSplitPinning.inclusion n σ)
    (hE : ∀ χ, ϑ.val.weightEquiv (characterAut σ χ) = S.L.conjugate w χ) (a : R) :
    Lie.targetMapLinear (S.p.toSplitPinning.basedRootDatumAutLift ϑ).asIso.hom kbar
        (adjoint (extG S.G) kbar (CameralValues.basePointAt n kbar) (S.corootVector a)) =
      S.corootVector (e a) := by
  rw [corootVector, S.lift_adjoint_expand_toral w ϑ hn hE, corootPoint_comp w e hcoroot,
    corootVector]

set_option maxHeartbeats 1000000 in
/-- `lift ϑ ∘ Ad n` carries each root vector to a nonzero multiple of the root vector of the
transported root. -/
theorem exists_lift_adjoint_raw {w : D.X ≃ₗ[ℤ] D.X} (e : R ≃ R)
    (hroot : ∀ a : R, w (D.datum.root a) = D.datum.root (e a))
    (ϑ : S.p.toSplitPinning.basedRootDatumAut)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of kbar))) ⟶ (extG S.G).X}
    {σ : S.p.toSplitPinning.torus ≅ S.p.toSplitPinning.torus}
    (hn : IsNormalizingPoint S.p.toSplitPinning.inclusion n σ)
    (hE : ∀ χ, ϑ.val.weightEquiv (characterAut σ χ) = S.L.conjugate w χ) (a : R) :
    ∃ c : kbar, c ≠ 0 ∧
      Lie.targetMapLinear (S.p.toSplitPinning.basedRootDatumAutLift ϑ).asIso.hom kbar
        (adjoint (extG S.G) kbar (CameralValues.basePointAt n kbar) (S.raw a)) =
        c • S.raw (e a) := by
  have hmem := lift_basePointAdjoint_mem_weightSpace S.p.toSplitPinning ϑ hn (S.mem a)
  rw [hE, S.L.conjugate_apply, hroot] at hmem
  have hj : S.L.weight (D.datum.root (e a)) =
      S.p.toSplitPinning.rootDatum.root (S.L.index.symm (e a)) := by
    rw [← S.L.root, Equiv.apply_symm_apply]
  rw [hj] at hmem
  have hm' := S.mem (e a)
  rw [hj] at hm'
  obtain ⟨c, hc⟩ := exists_smul_eq_of_mem_rootWeightSpace S.p.toSplitPinning _ hm'
    (S.nonzero _) hmem
  refine ⟨c, ?_, hc⟩
  rintro rfl
  rw [zero_smul] at hc
  apply S.nonzero a
  apply adjoint_injective kbar (CameralValues.basePointAt n kbar)
  apply targetMapLinear_iso_injective (S.p.toSplitPinning.basedRootDatumAutLift ϑ).asIso kbar
  rw [map_zero, map_zero]
  exact hc

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
/-- The split chart realizes a tame operator as soon as the transported coefficients satisfy
the bracket relations of the root vectors: for root triples `d = a + b` the structure
constants of `a, b` and of the transported roots intertwine the coefficients, and for
opposite roots the toral brackets do. -/
theorem realizes_of_relations (t : Transport R k) (v : ToralPoint D ℚ) (τ : TameOperator k)
    (hw : IsOfFinOrder (t.weight τ))
    (hcoroot : ∀ (a : R) (χ : D.X), D.datum.toLinearMap (t.weight τ χ)
      (D.datum.coroot (t.index τ a)) = D.datum.toLinearMap χ (D.datum.coroot a))
    (c : R → kbarˣ)
    (hc : ∀ a, (c a : kbar) = (t.residue τ a : kbar) * τ.multiplier (-v (D.datum.root a)))
    (hne1 : ∀ a b d : R, D.datum.root d = D.datum.root a + D.datum.root b →
      ⁅S.raw a, S.raw b⁆ ≠ 0)
    (hne2 : ∀ a b : R, D.datum.root b = -D.datum.root a → ⁅S.raw a, S.raw b⁆ ≠ 0)
    (hspan : ∀ a b : R, D.datum.root b = -D.datum.root a →
      ∃ κ : kbar, ⁅S.raw a, S.raw b⁆ = κ • S.corootVector a)
    (h1 : ∀ (a b d : R) (κ κ' : kbar), D.datum.root d = D.datum.root a + D.datum.root b →
      ⁅S.raw a, S.raw b⁆ = κ • S.raw d →
      ⁅S.raw (t.index τ a), S.raw (t.index τ b)⁆ = κ' • S.raw (t.index τ d) →
      κ * c d = c a * c b * κ')
    (h2 : ∀ (a b : R) (κ κ' : kbar), D.datum.root b = -D.datum.root a →
      ⁅S.raw a, S.raw b⁆ = κ • S.corootVector a →
      ⁅S.raw (t.index τ a), S.raw (t.index τ b)⁆ = κ' • S.corootVector (t.index τ a) →
      κ = c a * c b * κ') :
    ∃ (ϑ : S.p.toSplitPinning.basedRootDatumAut) (_ : IsOfFinOrder ϑ)
      (g : GeometricLie.Points kbar S.G),
      (∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
        ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
          S.autPoints (S.p.toSplitPinning.basedRootDatumAutLift ϑ) (g * S.point h * g⁻¹) =
            S.point h' ∧
          ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
            Lie.characterValue (S.L.weight (t.weight τ χ)) h') ∧
      ∀ z : Residues R k, S.autLie (S.p.toSplitPinning.basedRootDatumAutLift ϑ)
          (adjoint S.G kbar g (S.expand z)) = S.expand (t.act v τ z) := by
  obtain ⟨ϑ, hϑ, n, σ, hn, hE⟩ := S.L.exists_frame (t.index τ) (t.root τ) hcoroot hw
  obtain ⟨φ, hφ⟩ : ∃ φ : Additive (lieKernel (extG S.G) kbar) →
      Additive (lieKernel (extG S.G) kbar), ∀ X, φ X =
        Lie.targetMapLinear (S.p.toSplitPinning.basedRootDatumAutLift ϑ).asIso.hom kbar
          (adjoint (extG S.G) kbar (CameralValues.basePointAt n kbar) X) := ⟨_, fun X => rfl⟩
  have hφlie : ∀ X Y, φ ⁅X, Y⁆ = ⁅φ X, φ Y⁆ := fun X Y => by
    rw [hφ, hφ, hφ, Lie.adjoint_lie, Lie.targetMapLinear_lie]
  have hφsmul : ∀ (κ : kbar) X, φ (κ • X) = κ • φ X := fun κ X => by
    rw [hφ, hφ, map_smul, map_smul]
  have hφcor : ∀ a, φ (S.corootVector a) = S.corootVector (t.index τ a) := fun a => by
    rw [hφ]
    exact S.lift_adjoint_corootVector (t.index τ) hcoroot ϑ hn hE a
  choose c0 hc0 hφraw using fun a => S.exists_lift_adjoint_raw (t.index τ) (t.root τ) ϑ hn hE a
  have hφraw' : ∀ a, φ (S.raw a) = c0 a • S.raw (t.index τ a) := fun a => by
    rw [hφ]
    exact hφraw a
  have hbr : ∀ a b, φ ⁅S.raw a, S.raw b⁆ =
      (c0 a * c0 b) • ⁅S.raw (t.index τ a), S.raw (t.index τ b)⁆ := by
    intro a b
    rw [hφlie, hφraw', hφraw', smul_lie, lie_smul, smul_smul]
  have hwt : ∀ a : R, S.L.weight (D.datum.root a) =
      S.p.toSplitPinning.rootDatum.root (S.L.index.symm a) := fun a => by
    rw [← S.L.root, Equiv.apply_symm_apply]
  have hline : ∀ (d : R) (Y : Additive (lieKernel (extG S.G) kbar)),
      Y ∈ weightSpace S.p.toSplitPinning.inclusion (S.L.weight (D.datum.root d)) →
        ∃ κ : kbar, Y = κ • S.raw d := by
    intro d Y hY
    have hd := S.mem d
    rw [hwt] at hd hY
    exact exists_smul_eq_of_mem_rootWeightSpace S.p.toSplitPinning _ hd (S.nonzero d) hY
  have hbrmem : ∀ a b d : R, D.datum.root d = D.datum.root a + D.datum.root b →
      ∃ κ : kbar, ⁅S.raw a, S.raw b⁆ = κ • S.raw d := by
    intro a b d hd
    apply hline
    have h : ⁅S.raw a, S.raw b⁆ ∈ weightSpace S.p.toSplitPinning.inclusion
        (S.L.weight (D.datum.root a) + S.L.weight (D.datum.root b)) :=
      Lie.lie_mem_weightSpace_add S.p.toSplitPinning.inclusion (S.mem a) (S.mem b)
    rw [← map_add S.L.weight, ← hd] at h
    exact h
  have hindex_add : ∀ a b d : R, D.datum.root d = D.datum.root a + D.datum.root b →
      D.datum.root (t.index τ d) = D.datum.root (t.index τ a) + D.datum.root (t.index τ b) := by
    intro a b d hd
    rw [← t.root, ← t.root, ← t.root, hd, map_add]
  have hindex_neg : ∀ a b : R, D.datum.root b = -D.datum.root a →
      D.datum.root (t.index τ b) = -D.datum.root (t.index τ a) := by
    intro a b hb
    rw [← t.root, ← t.root, hb, map_neg]
  let f : R → kbarˣ := fun a => c a * (Units.mk0 (c0 a) (hc0 a))⁻¹
  have hf : ∀ a, ((f a : kbarˣ) : kbar) * c0 a = c a := fun a => by
    simp only [f, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [mul_assoc, inv_mul_cancel₀ (hc0 a), mul_one]
  have hf1 : ∀ a b d : R, D.datum.root d = D.datum.root a + D.datum.root b →
      f d = f a * f b := by
    intro a b d hd
    obtain ⟨κ, hκ⟩ := hbrmem a b d hd
    obtain ⟨κ', hκ'⟩ := hbrmem _ _ _ (hindex_add a b d hd)
    have hκ0 : κ ≠ 0 := by
      rintro rfl
      exact hne1 a b d hd (by rw [hκ, zero_smul])
    have hrel : κ * c0 d = c0 a * c0 b * κ' := by
      have h := hbr a b
      rw [hκ, hκ', hφsmul, hφraw', smul_smul, smul_smul] at h
      exact smul_left_injective kbar (S.nonzero _) h
    have h1' := h1 a b d κ κ' hd hκ hκ'
    have key : (c d : kbar) * (c0 a * c0 b) = c a * c b * c0 d :=
      mul_left_cancel₀ hκ0 (by linear_combination (c0 a * c0 b) * h1' - (c a * c b) * hrel)
    apply Units.ext
    simp only [f, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, div_mul_div_comm,
      div_eq_div_iff (hc0 d) (mul_ne_zero (hc0 a) (hc0 b))]
    exact key
  have hf2 : ∀ a b : R, D.datum.root b = -D.datum.root a → f a * f b = 1 := by
    intro a b hb
    obtain ⟨κ, hκ⟩ := hspan a b hb
    obtain ⟨κ', hκ'⟩ := hspan _ _ (hindex_neg a b hb)
    have hκ0 : κ ≠ 0 := by
      rintro rfl
      exact hne2 a b hb (by rw [hκ, zero_smul])
    have hcor : S.corootVector (t.index τ a) ≠ 0 := by
      intro h0
      exact hne2 _ _ (hindex_neg a b hb) (by rw [hκ', h0, smul_zero])
    have hrel : κ = c0 a * c0 b * κ' := by
      have h := hbr a b
      rw [hκ, hκ', hφsmul, hφcor, smul_smul] at h
      exact smul_left_injective kbar hcor h
    have h2' := h2 a b κ κ' hb hκ hκ'
    have hκ'0 : κ' ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hrel
      exact hκ0 hrel
    have key : (c a : kbar) * c b = c0 a * c0 b :=
      mul_right_cancel₀ hκ'0 (by rw [← h2', ← hrel])
    apply Units.ext
    simp only [f, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_mul_div_comm,
      div_eq_one_iff_eq (mul_ne_zero (hc0 a) (hc0 b))]
    exact key
  let := unitsDivisibleBy kbar
  obtain ⟨ψ, hψ⟩ := exists_addMonoidHom_root_eq S.p.toSplitPinning.rootDatum
    S.p.toSplitPinning.base (fun j => Additive.ofMul (f (S.L.index j)))
    (fun j => by
      have hb : D.datum.root (S.L.index (S.p.toSplitPinning.rootDatum.reflectionPerm j j)) =
          -D.datum.root (S.L.index j) := by
        apply S.L.weight.injective
        rw [map_neg, S.L.root, S.L.root, RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self]
      have h := hf2 _ _ hb
      rw [eq_inv_of_mul_eq_one_right h, ofMul_inv])
    (fun i j l hl => by
      have hd : D.datum.root (S.L.index l) =
          D.datum.root (S.L.index i) + D.datum.root (S.L.index j) := by
        apply S.L.weight.injective
        rw [map_add, S.L.root, S.L.root, S.L.root]
        exact hl
      rw [hf1 _ _ _ hd, ofMul_mul])
  obtain ⟨s, hs⟩ := exists_torus_characterValue_eq S.p.toSplitPinning.isSplitTorus ψ
  have hcv : ∀ a : R, Lie.characterValue (S.L.weight (D.datum.root a)) s = f a := fun a => by
    rw [hwt, hs, hψ]
    simp only [toMul_ofMul, Equiv.apply_symm_apply]
  have hroots : ∀ a : R,
      Lie.targetMapLinear (S.p.toSplitPinning.basedRootDatumAutLift ϑ).asIso.hom kbar
        (adjoint (extG S.G) kbar
          (CameralValues.basePointAt n kbar * (s ≫ S.p.toSplitPinning.inclusion.hom.hom))
          (S.raw a)) =
        ((t.residue τ a : kbar) * τ.multiplier (-v (D.datum.root a))) • S.raw (t.index τ a) := by
    intro a
    rw [lift_adjoint_of_mem_weightSpace S.p.toSplitPinning ϑ n s (S.mem a)]
    have e : Lie.targetMapLinear (S.p.toSplitPinning.basedRootDatumAutLift ϑ).asIso.hom kbar
        (basePointAdjoint n (S.raw a)) = c0 a • S.raw (t.index τ a) := hφraw a
    rw [e, smul_smul, hcv, hf, hc]
  exact ⟨ϑ, hϑ, Lie.affineBaseChangeEquiv k kbar S.G kbar
      (CameralValues.basePointAt n kbar * (s ≫ S.p.toSplitPinning.inclusion.hom.hom)),
    fun h => S.realizes_torus_of_frame t τ ϑ hn hE s h,
    fun z => S.realizes_lie_of_frame t v τ ϑ hn hE s hroots z⟩

end SplitChart

end SplitSide

end Langlands.Endoscopy.Weighted.Facet
