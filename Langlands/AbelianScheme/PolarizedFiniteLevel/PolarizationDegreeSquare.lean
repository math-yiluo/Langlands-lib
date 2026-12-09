import Langlands.AbelianScheme.FieldSymmetricMultiplicationPullbackProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicFibreCohomologyProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.Pullback
import Langlands.AlgebraicGeometry.FiniteFlatConstantRankCompositionProof
import Langlands.AlgebraicGeometry.Modules.SmoothProperLineBundleFiniteCohomologyProof
import Langlands.AlgebraicGeometry.Picard.PolarizationDiagonalMumfordProof

/-! # Square degree of a polarization -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules Langlands.AlgebraicGeometry.Modules.DerivedSections

/-- A polarization of specified relative dimension on a connected locally
noetherian base has positive square degree, computed at a geometric point. -/
theorem DualWitness.exists_pos_hasDegreeSquare
    (P : Prerequisites.{u}) {S : Scheme.{u}} [IsLocallyNoetherian S] [ConnectedSpace S]
    {A : AbelianScheme S} {g : ℕ} (hg : A.HasRelativeDimension g) (W : DualWitness A)
    {lam : A ⟶ W.dual P} (hpol : W.IsPolarization P lam)
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ S) :
    ∃ d : ℕ, 0 < d ∧ HasDegreeSquare lam d := by
  let A' := (baseChange s).obj A
  let V := W.pullback P s
  let f := W.pullbackMap P s V lam
  let e := W.baseChangeIso P s V
  let f₀ := (baseChange s).map lam
  have hpol' : V.IsPolarization P f :=
    P.polarizationBaseChange P.preservation P.square P.universality P.stability P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility S _ s A
      W.hasDual W.geometry W.inverseBundle W.evaluation
      V.hasDual V.geometry V.inverseBundle V.evaluation lam hpol
  let L := poincareDiagonalBundle A' V.hasDual (V.parameterMap P f)
  have hL : L.IsAmple := by
    apply poincareDiagonal_isAmple_of_fieldPresentation P K A' V
    rw [DualWitness.parameterMap_pullbackMap]
    exact hpol.2 K s
  obtain ⟨B, evB, M, evM, he⟩ := polarizationDiagonalMumford P.preservation
    P.square P.universality P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability _ A' V.hasDual V.geometry
    V.inverseBundle V.evaluation f hpol'
  have hfinite : HasFiniteCohomology A'.X.hom L.obj :=
    smoothProperLineBundleFiniteCohomology K A'.X.left A'.X.hom
      inferInstance inferInstance L
  let m : A' ⟶ A' := 2 • 𝟙 A'
  have hm : groupHom m = GroupScheme.multiplication A'.toGrp (2 : ℤ) := by
    simpa only [Nat.cast_ofNat] using groupHom_nsmul_id_eq_multiplication A' 2
  obtain ⟨hmul, hrank⟩ := multiplication_isIsogeny_finrank_of_symmetricMultiplication
    GroupScheme.fieldSymmetricMultiplicationPullback A' g
    (hasRelativeDimension_baseChange A g hg s) L hL 2 (by decide)
  have hmiso : IsIsogeny m := by
    change GroupScheme.IsIsogeny (groupHom m)
    rw [hm]
    exact hmul
  have hmrank : HasConstantDegree (hom m) (2 ^ (2 * g)) := by
    intro x
    change (groupHom m).hom.hom.left.finrank x = _
    rw [hm]
    exact hrank x
  have hmf : m ≫ f = 2 • f := by
    simp only [m, Preadditive.nsmul_comp, Category.id_comp]
  have hdouble : IsIsogeny (2 • f) := hmf ▸ hmiso.comp hpol'.1
  let d₂ := (eulerCharacteristic A'.X.hom L.obj hfinite).natAbs
  have hd₂ : HasDegreeSquare (2 • f) d₂ := by
    intro y
    have hsquare := algClosedFieldAmpleMumfordEulerSquare P.preservation P.square K
      A' V.hasDual L hL hfinite B evB M evM (groupHom (2 • f)).hom.hom he.symm
      hdouble.1 hdouble.2.1 y
    simpa only [d₂, Int.natAbs_pow, Int.natAbs_natCast] using
      (congrArg Int.natAbs hsquare).symm
  let y := unitSection (V.dual P) (IsLocalRing.closedPoint K)
  let r := (hom f).finrank y
  let : IsFinite (hom f) := hpol'.1.1
  let : Flat (hom f) := hpol'.1.2.1
  let : IsFinite (hom m) := hmiso.1
  let : Flat (hom m) := hmiso.2.1
  have : ConnectedSpace (V.dual P).X.left :=
    GeometricallyConnected.connectedSpace (V.dual P).X.hom (V.dual P).X.hom.isOpenMap
  have : IsLocallyNoetherian (V.dual P).X.left :=
    LocallyOfFiniteType.isLocallyNoetherian (V.dual P).X.hom
  have hconst : HasConstantDegree (hom f) r :=
    fun z => (isLocallyConstant_finrank_of_isIsogeny f hpol'.1).apply_eq_of_preconnectedSpace z y
  have hcomp := Langlands.AlgebraicGeometry.finiteFlatConstantRankComposition _ _ _
    (hom m) (hom f) _ r hmrank hconst y
  rw [← hom_comp, hmf, hd₂ y, mul_comm 2 g, pow_mul] at hcomp
  have hdvd : 2 ^ g ∣ d₂ :=
    (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp ⟨r, hcomp⟩
  obtain ⟨d, hd⟩ := hdvd
  rw [hd, mul_pow] at hcomp
  have hrd : r = d ^ 2 :=
    (Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos (by decide : 0 < (2 : ℕ)) _) _) hcomp).symm
  have hrpos : 0 < r :=
    (Scheme.Hom.one_le_finrank_iff_surjective (hom f)).mpr hpol'.1.2.2 y
  have hdpos : 0 < d := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h, hrd] at hrpos
  have hfdeg : HasDegreeSquare f d := fun z => (hconst z).trans hrd
  let : IsFinite (hom lam) := hpol.1.1
  let : Flat (hom lam) := hpol.1.2.1
  let : IsFinite (hom f₀) := (hpol.1.baseChange s).1
  let : Flat (hom f₀) := (hpol.1.baseChange s).2.1
  have hf₀ : HasDegreeSquare f₀ d := by
    change HasConstantDegree (hom (f₀ ≫ e.hom)) (d ^ 2) at hfdeg
    rw [hom_comp] at hfdeg
    exact (hasConstantDegree_post_iso_iff (hom f₀) (underlyingSchemeIso e) _).mp hfdeg
  let z₀ := unitSection ((baseChange s).obj (W.dual P)) (IsLocalRing.closedPoint K)
  let z := pullback.fst (W.dual P).X.hom s z₀
  have hz : (hom lam).finrank z = d ^ 2 :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ (hom_baseChange_isPullback s lam) z₀).symm.trans
      (hf₀ z₀)
  have : ConnectedSpace (W.dual P).X.left :=
    GeometricallyConnected.connectedSpace (W.dual P).X.hom (W.dual P).X.hom.isOpenMap
  exact ⟨d, hdpos, fun x =>
    ((isLocallyConstant_finrank_of_isIsogeny lam hpol.1).apply_eq_of_preconnectedSpace x z).trans hz⟩

/-- The positive square root of the degree of a polarization, computed using
the given geometric fibre. -/
def DualWitness.degreeIndex
    (P : Prerequisites.{u}) {S : Scheme.{u}} [IsLocallyNoetherian S] [ConnectedSpace S]
    {A : AbelianScheme S} {g : ℕ} (hg : A.HasRelativeDimension g) (W : DualWitness A)
    {lam : A ⟶ W.dual P} (hpol : W.IsPolarization P lam)
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ S) : ℕ :=
  Classical.choose (W.exists_pos_hasDegreeSquare P hg hpol s)

theorem DualWitness.degreeIndex_spec
    (P : Prerequisites.{u}) {S : Scheme.{u}} [IsLocallyNoetherian S] [ConnectedSpace S]
    {A : AbelianScheme S} {g : ℕ} (hg : A.HasRelativeDimension g) (W : DualWitness A)
    {lam : A ⟶ W.dual P} (hpol : W.IsPolarization P lam)
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ S) :
    0 < W.degreeIndex P hg hpol s ∧ HasDegreeSquare lam (W.degreeIndex P hg hpol s) :=
  Classical.choose_spec (W.exists_pos_hasDegreeSquare P hg hpol s)

#print axioms DualWitness.exists_pos_hasDegreeSquare
#print axioms DualWitness.degreeIndex_spec

end Langlands.AbelianScheme.PolarizedFiniteLevel
