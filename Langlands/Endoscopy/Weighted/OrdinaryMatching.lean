import Langlands.Endoscopy.Weighted.LabelledChart
import Langlands.Endoscopy.Weighted.StandardTransfer
import Langlands.Endoscopy.Weighted.ReductionHaarProof

/-! # Ordinary comparison in common cocharacter coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalDuality Representation
open scoped CategoryTheory.MonObj NNReal ENNReal

universe u

variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {k : Type*} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ} {P : LabelField π₀ π} {Q : LabelField π₀ π'}
  {ρ : Γ →* D.datum.Aut} {S : Set D.I} {l : ToralLabel D (AlgebraicClosure k)}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {U : CommGroupScheme (Spec (CommRingCat.of L))}

section Mass

variable [IsAffine T.X.left] {X : Type*} [AddCommGroup X]
  (e : X ≃ₗ[ℤ] geometricCharacters T) (hT : IsTorus T.toGrp)

/-- Mass of the maximal compact for the reduction measure. -/
def compactRatio : ℝ≥0 :=
  ((torusPositive T hT).relIndex (Plancherel.rationalCommonNormKernel T.toGrp) : ℝ≥0) *
    reductionMass e

theorem compactRatio_pos : 0 < compactRatio e hT := by
  obtain ⟨he, _, hK, hPK, h⟩ := reductionHaar e hT
  exact mul_pos (Nat.cast_pos.mpr (((h _ hK).2 hPK).1)) he

theorem compactRatio_eq (dt : pointMeasure T) (hdt : ReductionHaar e hT dt) :
    dt (Plancherel.rationalCommonNormKernel T.toGrp : Set (rationalPoints T.toGrp)) =
      ↑(compactRatio e hT) := by
  obtain ⟨_, _, hK, hPK, h⟩ := reductionHaar e hT
  simpa only [compactRatio, ENNReal.coe_mul, ENNReal.coe_natCast] using
    ((h _ hK).2 hPK).2 dt hdt

end Mass

namespace LabelledChart

variable (A : LabelledChart P ρ S l T) (B : LabelledChart Q ρ S l U)

/-- An ordinary index with the specified value on each coroot lift. -/
def Presents {C : Type*} (f : C → Coinvariants (torusAction F (SeparableClosure F) T))
    (w : C → ℂ) (χ : D.Y → ℂ) : Prop :=
  IsOrdinaryIndex (Submodule.span ℤ (D.datum.coroot '' S)) A.projection f ∧
    ∀ a y, y ∈ Submodule.span ℤ (D.datum.coroot '' S) → A.projection y = f a → w a = χ y

theorem presents_one {C : Type*} {f : C → Coinvariants (torusAction F (SeparableClosure F) T)}
    (hf : IsOrdinaryIndex (Submodule.span ℤ (D.datum.coroot '' S)) A.projection f) :
    A.Presents f (fun _ => 1) (fun _ => 1) :=
  ⟨hf, fun _ _ _ _ => rfl⟩

section Geometric

open RationalLie StableOrbit GeometricLie Multiplicative

local notation "Ksep" => SeparableClosure F

set_option maxHeartbeats 600000 in
/-- In the geometric convention the inverse character is evaluated on
the given lift, with no additional sign on the cocharacter. -/
theorem presents_geometric (H : OrdinaryKernelStatement.{u})
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (hM : IsQuasiSplit M) (x : Space M)
    (hT : IsTorus T.toGrp) (j : T.toGrp ⟶ M)
    (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j) (hm : IsMaximalTorus j)
    {I : Type u} (E : RootDatum I (characterLattice (baseChanged F Ksep T))
      (cocharacterLattice (baseChanged F Ksep T)))
    (hE : IsGeometricDatum F Ksep T M hM.isConnectedReductive j E)
    (he : A.cocharacters '' (D.datum.coroot '' S) = Set.range E.coroot)
    (d : TorusH1 F Ksep T ≃* TorusClasses F Ksep T) (hd : IsTorusClassMap F Ksep T d)
    (O : LieClassPoints (Points Ksep M) (extend Ksep M x))
    (κ : fixedDual (torusAction F Ksep T)) {χ : D.Y → ℂ}
    (hχ : ∀ y, ((κ⁻¹).val (ofAdd (A.cocharacters y)) : ℂ) = χ y) :
    A.Presents (ordinaryClass Ksep M x j hj O d) (classWeight Ksep M x j hj O d κ⁻¹) χ := by
  refine ⟨isOrdinaryIndex (F := F) (K := Ksep) (D := D) H M hM x T hT j hj hm E hE d hd O S
    A.cocharacters he, ?_⟩
  intro a y _ hy
  exact (classWeight_of_lift (F := F) (K := Ksep) (T := T) (M := M) (x := x) (j := j)
    (hj := hj) (A := O) (d := d) κ⁻¹ a (A.cocharacters y) hy).trans (hχ y)

end Geometric

variable [IsAffine T.X.left] [IsAffine U.X.left] (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)

theorem compactRatio_match (ha : A.Reconstructs) (hb : B.Reconstructs)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k))
    (hi : (torusPositive T hT).relIndex (Plancherel.rationalCommonNormKernel T.toGrp) =
      (torusPositive U hU).relIndex (Plancherel.rationalCommonNormKernel U.toGrp)) :
    compactRatio A.characters hT = compactRatio B.characters hU := by
  rw [compactRatio, compactRatio, hi, A.mass ha hp, B.mass hb hp]

variable (R : LieUnitFamily π ρ S) (Z : LieUnitFamily π' ρ S)
  (b : RegularParameter π ρ S) (c : RegularParameter π' ρ S)
  (f : (R.data b).C → Coinvariants (torusAction F (SeparableClosure F) T))
  (g : (Z.data c).C → Coinvariants (torusAction L (SeparableClosure L) U))

/-- Equality at the constant facet test whenever the ordinary classes have
a common lift in the Levi coroot lattice. Each field uses its own torus measure. -/
def MatchingFacets (count dim : ℕ) : Prop :=
  ∀ a a' y, y ∈ Submodule.span ℤ (D.datum.coroot '' S) →
    A.projection y = f a → B.projection y = g a' →
    (R.data b).facetTerm (R.measures b) (hyperspecialMass (Nat.card k) count dim)
        (compactRatio A.characters hT) a =
      (Z.data c).facetTerm (Z.measures c) (hyperspecialMass (Nat.card k) count dim)
        (compactRatio B.characters hU) a'

theorem compared (ha : A.Reconstructs) (hb : B.Reconstructs)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k))
    (hi : (torusPositive T hT).relIndex (Plancherel.rationalCommonNormKernel T.toGrp) =
      (torusPositive U hU).relIndex (Plancherel.rationalCommonNormKernel U.toGrp))
    {w : (R.data b).C → ℂ} {v : (Z.data c).C → ℂ} {χ : D.Y → ℂ}
    (hf : A.Presents f w χ) (hg : B.Presents g v χ)
    {count dim : ℕ} (hn : 0 < count)
    (ht : A.MatchingFacets B hT hU R Z b c f g count dim) :
    R.Compared Z (Nat.card k) b c w v := by
  obtain ⟨e, he⟩ := hf.1.equiv hg.1 (A.projection_eq_iff B ha hb hp)
  refine ⟨e, count, dim, fun _ => compactRatio A.characters hT,
    ⟨Nat.card_pos, hn, fun a => ⟨compactRatio_pos _ _, ?_⟩⟩, ?_⟩
  · obtain ⟨y, hy, hya⟩ := hf.1.exists_lift a
    have h := ht a (e a) y hy hya ((he a y).mp hya)
    rwa [← A.compactRatio_match B hT hU ha hb hp hi] at h
  · intro a
    obtain ⟨y, hy, hya⟩ := hf.1.exists_lift a
    exact (hf.2 a y hy hya).trans (hg.2 _ y hy ((he a y).mp hya)).symm

end LabelledChart
end Langlands.Endoscopy.Weighted
