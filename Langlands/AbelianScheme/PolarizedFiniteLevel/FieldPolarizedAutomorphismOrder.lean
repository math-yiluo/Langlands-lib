import Langlands.AbelianScheme.FieldAmpleExistenceProof
import Langlands.AbelianScheme.FieldSymmetricMultiplicationPullbackProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicFibreCohomologyProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicFieldEmbeddingProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.GeometricPointRigidity
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationDoubleDegree
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationDoublingDivisionProof
import Langlands.AbelianScheme.Tate.GeometricTorsionRankProof
import Langlands.AbelianScheme.Tate.PrimitiveHom
import Langlands.AbelianScheme.Tate.PrimeToPIntegralLatticeReflection
import Langlands.AlgebraicGeometry.FiniteFlatConstantRankCompositionProof
import Langlands.AlgebraicGeometry.Modules.SmoothProperLineBundleFiniteCohomologyProof
import Langlands.AlgebraicGeometry.Picard.AlgClosedFieldAmpleEulerInverseScalingCoprimeExtension
import Langlands.AlgebraicGeometry.SurjectiveReducedEpi

/-! # Finite order of polarized automorphisms over algebraically closed fields -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open GroupScheme.Tate
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules Langlands.AlgebraicGeometry.Modules.DerivedSections

variable {K : Type u} [Field K] [IsAlgClosed K]
local notation "S" => Spec (CommRingCat.of K)
variable {A : AbelianScheme (Spec (CommRingCat.of K))} {g : ℕ}
  (P : Prerequisites.{u}) (W : DualWitness A) (lam : A ⟶ W.dual P)

/-- In arbitrary characteristic the double of a polarization over an
algebraically closed field has positive square degree. -/
theorem DualWitness.exists_pos_hasDegreeSquare_double_of_field
    (hpol : W.IsPolarization P lam) :
    ∃ d : ℕ, 0 < d ∧ HasDegreeSquare (2 • lam) d := by
  let t : S ⟶ S := 𝟙 S
  let B := (baseChange t).obj A
  let V := W.pullback P t
  let f := W.pullbackMap P t V lam
  let E := W.baseChangeIso P t V
  have hpol' : V.IsPolarization P f :=
    P.polarizationBaseChange P.preservation P.square P.universality P.stability P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility S _ t A
      W.hasDual W.geometry W.inverseBundle W.evaluation
      V.hasDual V.geometry V.inverseBundle V.evaluation lam hpol
  let L := poincareDiagonalBundle B V.hasDual (V.parameterMap P f)
  have hL : L.IsAmple := by
    apply poincareDiagonal_isAmple_of_fieldPresentation P K B V
    rw [DualWitness.parameterMap_pullbackMap]
    exact hpol.2 K t
  obtain ⟨M, evM, N, evN, he⟩ := polarizationDiagonalMumford P.preservation
    P.square P.universality P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability _ B V.hasDual V.geometry
    V.inverseBundle V.evaluation f hpol'
  have hfinite : HasFiniteCohomology B.X.hom L.obj :=
    smoothProperLineBundleFiniteCohomology K B.X.left B.X.hom
      inferInstance inferInstance L
  have hf : IsIsogeny (2 • f) :=
    (polarizationDoublingDivision P S B V f 1 one_pos (by simpa using hpol')).1
  let d := (eulerCharacteristic B.X.hom L.obj hfinite).natAbs
  have hd : HasDegreeSquare (2 • f) d := by
    intro y
    have hsquare := algClosedFieldAmpleMumfordEulerSquare P.preservation P.square K
      B V.hasDual L hL hfinite M evM N evN (groupHom (2 • f)).hom.hom he.symm
      hf.1 hf.2.1 y
    simpa only [d, Int.natAbs_pow, Int.natAbs_natCast] using
      (congrArg Int.natAbs hsquare).symm
  have hdpos : 0 < d := by
    let y := unitSection (V.dual P) (IsLocalRing.closedPoint K)
    let : IsFinite (hom (2 • f)) := hf.1
    let : Flat (hom (2 • f)) := hf.2.1
    let : IsLocallyNoetherian (V.dual P).X.left :=
      LocallyOfFiniteType.isLocallyNoetherian (V.dual P).X.hom
    let : LocallyOfFinitePresentation (hom (2 • f)) := inferInstance
    have hy := (Scheme.Hom.one_le_finrank_iff_surjective (f := hom (2 • f))).2 hf.2.2 y
    rw [hd y] at hy
    exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hy)
  have htotal : IsIsogeny (2 • lam) :=
    (polarizationDoublingDivision P S A W lam 1 one_pos (by simpa using hpol)).1
  let b := (baseChange t).map (2 • lam)
  have hfb : 2 • f = b ≫ E.hom := by
    change 2 • ((baseChange t).map lam ≫ E.hom) = (baseChange t).map (2 • lam) ≫ E.hom
    rw [Functor.map_nsmul, Preadditive.nsmul_comp]
  have hb : HasDegreeSquare b d := by
    let : IsFinite (hom b) := (htotal.baseChange t).1
    let : Flat (hom b) := (htotal.baseChange t).2.1
    rw [hfb] at hd
    exact (hasConstantDegree_post_iso_iff (hom b) (underlyingSchemeIso E) (d ^ 2)).mp hd
  let y₀ := unitSection ((baseChange t).obj (W.dual P)) (IsLocalRing.closedPoint K)
  let y := pullback.fst (W.dual P).X.hom t y₀
  let : IsFinite (hom (2 • lam)) := htotal.1
  let : Flat (hom (2 • lam)) := htotal.2.1
  have hy : (hom (2 • lam)).finrank y = d ^ 2 :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ (hom_baseChange_isPullback t (2 • lam)) y₀).symm.trans
      (hb y₀)
  have : ConnectedSpace (W.dual P).X.left :=
    GeometricallyConnected.connectedSpace (W.dual P).X.hom (W.dual P).X.hom.isOpenMap
  exact ⟨d, hdpos, fun z =>
    ((isLocallyConstant_finrank_of_isIsogeny (2 • lam) htotal).apply_eq_of_preconnectedSpace
      z y).trans hy⟩

/-- An actual automorphism that preserves the positive rational ray of an
isogeny to the dual preserves that isogeny. Compare the degrees of the two
positive integer multiples of the isogeny. -/
theorem DualWitness.eq_of_pos_nsmul_transport
    (hg : A.HasRelativeDimension g) (hgpos : 0 < g) (hlam : IsIsogeny lam)
    (e : A ≅ A) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : m • (e.hom ≫ lam ≫ W.map P W e.hom) = n • lam) :
    e.hom ≫ lam ≫ W.map P W e.hom = lam := by
  let B := W.dual P
  let e' := W.mapIso P W e
  let y := unitSection B (IsLocalRing.closedPoint K)
  let r := (hom lam).finrank y
  let : IsLocallyNoetherian B.X.left := LocallyOfFiniteType.isLocallyNoetherian B.X.hom
  let : IsFinite (hom lam) := hlam.1
  let : Flat (hom lam) := hlam.2.1
  let : LocallyOfFinitePresentation (hom lam) := inferInstance
  have hrpos : 0 < r :=
    (Scheme.Hom.one_le_finrank_iff_surjective (f := hom lam)).2 hlam.2.2 y
  have : ConnectedSpace B.X.left :=
    GeometricallyConnected.connectedSpace B.X.hom B.X.hom.isOpenMap
  have hr : HasConstantDegree (hom lam) r :=
    fun z => (isLocallyConstant_finrank_of_isIsogeny lam hlam).apply_eq_of_preconnectedSpace z y
  obtain ⟨H, hH⟩ := GroupScheme.fieldAmpleExistence K A.toGrp A.smooth A.proper
    A.geometricallyConnected
  have hmultiple (k : ℕ) (hk : 0 < k) :
      IsIsogeny (k • 𝟙 A) ∧ HasConstantDegree (hom (k • 𝟙 A)) (k ^ (2 * g)) := by
    change GroupScheme.IsIsogeny (groupHom (k • 𝟙 A)) ∧
      (∀ x, (groupHom (k • 𝟙 A)).hom.hom.left.finrank x = k ^ (2 * g))
    rw [groupHom_nsmul_id_eq_multiplication]
    exact multiplication_isIsogeny_finrank_of_symmetricMultiplication
      GroupScheme.fieldSymmetricMultiplicationPullback A g hg H hH k hk
  have hdegree (k : ℕ) (hk : 0 < k) :
      IsIsogeny (k • lam) ∧ HasConstantDegree (hom (k • lam)) (k ^ (2 * g) * r) := by
    obtain ⟨hi, hdeg⟩ := hmultiple k hk
    have hcomp : k • lam = (k • 𝟙 A) ≫ lam := by rw [Preadditive.nsmul_comp, Category.id_comp]
    let : IsFinite (hom (k • 𝟙 A)) := hi.1
    let : Flat (hom (k • 𝟙 A)) := hi.2.1
    refine ⟨hcomp ▸ hi.comp hlam, ?_⟩
    rw [hcomp, hom_comp]
    exact Langlands.AlgebraicGeometry.finiteFlatConstantRankComposition _ _ _
      (hom (k • 𝟙 A)) (hom lam) _ _ hdeg hr
  obtain ⟨hmi, hmr⟩ := hdegree m hm
  let : IsFinite (hom (m • lam)) := hmi.1
  let : Flat (hom (m • lam)) := hmi.2.1
  have hme : m • (e.hom ≫ lam ≫ W.map P W e.hom) =
      e.hom ≫ (m • lam) ≫ e'.hom := by
    change _ = e.hom ≫ (m • lam) ≫ W.map P W e.hom
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul]
  have hdeg := (hmr.post_iso (underlyingSchemeIso e')).pre_iso (underlyingSchemeIso e)
  have hdeg' : HasConstantDegree (hom (n • lam)) (m ^ (2 * g) * r) := by
    rw [← he, hme, hom_comp, hom_comp]
    exact hdeg
  have hpow : m ^ (2 * g) = n ^ (2 * g) :=
    Nat.eq_of_mul_eq_mul_right hrpos ((hdeg' y).symm.trans ((hdegree n hn).2 y))
  have hmn : m = n := (Nat.pow_left_inj (by omega : 2 * g ≠ 0)).mp hpow
  exact Tate.hom_nsmul_injective_of_pos hm (he.trans (by rw [hmn]))

private def fullLevelOfField (hg : A.HasRelativeDimension g) {n : ℕ}
    (hn : 0 < n) (hu : IsUnit (n : Γ(S, ⊤))) :
    FullLevel A g n := by
  let : NeZero n := ⟨hn.ne'⟩
  let T := Over.mk (𝟙 S)
  let e := Classical.choice (Tate.geometricTorsionRank S A g hg n hn hu K (𝟙 S)).1
  let b : Module.Basis (Fin (2 * g)) (ZMod n) (Level A.toGrp T n) :=
    (Pi.basisFun (ZMod n) (Fin (2 * g))).map e
  refine ⟨b, ?_⟩
  intro Ω _ _ s
  let T' := Over.mk s
  let a : T' ⟶ T := Over.homMk s (Category.comp_id s)
  let r : Level A.toGrp T n →ₗ[ZMod n] Level A.toGrp T' n :=
    { levelRestrict A.toGrp a n with
      map_smul' := ZMod.map_smul (levelRestrict A.toGrp a n) }
  have : Epi s := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    exact Langlands.AlgebraicGeometry.SurjectiveReducedEpi.epi_SpecMap_of_fields φ
  have hi : Function.Injective r := by
    intro x y hxy
    apply toSection_injective A.toGrp T n
    apply Over.OverMorphism.ext
    exact (cancel_epi s).mp (congrArg (fun z : Level A.toGrp T' n =>
      (Additive.toMul z).val.left) hxy)
  obtain ⟨e'⟩ := (Tate.geometricTorsionRank S A g hg n hn hu Ω s).1
  let : Finite (Level A.toGrp T' n) := Finite.of_equiv _ e'.toEquiv
  have hb : Function.Bijective r := (Nat.bijective_iff_injective_and_card r).mpr
    ⟨hi, (Tate.geometricTorsionRank S A g hg n hn hu K (𝟙 S)).2.trans
      (Tate.geometricTorsionRank S A g hg n hn hu Ω s).2.symm⟩
  exact ⟨b.map (LinearEquiv.ofBijective r hb), fun i => by rw [Module.Basis.map_apply]; rfl⟩

private def torsionPerm (A : AbelianScheme (Spec (CommRingCat.of K))) (n : ℕ) :
    Aut A →* Equiv.Perm (Level A.toGrp (Over.mk (𝟙 S)) n) where
  toFun e := (levelIsoLinear e.asIso (Over.mk (𝟙 S)) n).toEquiv
  map_one' := Equiv.ext fun x => by
    apply toSection_injective A.toGrp (Over.mk (𝟙 S)) n
    exact Category.comp_id (Additive.toMul x).val
  map_mul' e f := Equiv.ext fun x => Tate.levelMap_comp (Over.mk (𝟙 S))
    f.asIso.hom e.asIso.hom n x

/-- An automorphism preserving a polarization over an algebraically closed
field has finite order. A positive power acts trivially on torsion at a
sufficiently large invertible level, where polarized rigidity applies. -/
theorem DualWitness.isOfFinOrder_of_polarization
    (hg : A.HasRelativeDimension g) (hgpos : 0 < g) (hpol : W.IsPolarization P lam)
    (e : Aut A) (he : e.asIso.hom ≫ lam ≫ W.map P W e.asIso.hom = lam) :
    IsOfFinOrder e := by
  obtain ⟨d, hd, hdeg⟩ := W.exists_pos_hasDegreeSquare_double_of_field P lam hpol
  let M := (cubicProjectiveDimension g d + 1) * (6 ^ g * d * Nat.factorial g)
  obtain ⟨n, hn, hnK, hnM⟩ := exists_nat_cast_ne_zero_gt K (M : ℚ)
  have hn' : 0 < n := hn
  let : NeZero n := ⟨hn'.ne'⟩
  have hMn : M < n := by exact_mod_cast hnM
  have hu : IsUnit (n : Γ(S, ⊤)) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hnK).map (Scheme.ΓSpecIso (.of K)).inv.hom
  let a : Datum P S g d n :=
    ⟨A, hg, W, 2 • lam, polarizationDoublingDivision P S A W lam 1 one_pos
      (by simpa using hpol), hdeg, fullLevelOfField hg hn' hu⟩
  let ρ := torsionPerm A n
  obtain ⟨b⟩ := (Tate.geometricTorsionRank S A g hg n hn' hu K (𝟙 S)).1
  let : Finite (Level A.toGrp (Over.mk (𝟙 S)) n) := Finite.of_equiv _ b.toEquiv
  obtain ⟨k, hk, hρ⟩ := (isOfFinOrder_of_finite (ρ e)).exists_pow_eq_one
  have hfix (j : ℕ) :
      (e ^ j).asIso.hom ≫ lam ≫ W.map P W (e ^ j).asIso.hom = lam := by
    induction j with
    | zero => simp [Aut.one_asIso]
    | succ j ih =>
      rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, DualWitness.map_comp P W W W]
      calc
        _ = e.asIso.hom ≫ ((e ^ j).asIso.hom ≫ lam ≫ W.map P W (e ^ j).asIso.hom) ≫
            W.map P W e.asIso.hom := by simp only [Category.assoc]
        _ = lam := by rw [ih, he]
  let α : PolarizedIso a a :=
    { abelianIso := (e ^ k).asIso
      polarization_eq := by
        change 2 • lam = (e ^ k).asIso.hom ≫ (2 • lam) ≫ W.map P W (e ^ k).asIso.hom
        rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, hfix]
      level_eq i := by
        have h := congrArg (fun σ : Equiv.Perm (Level A.toGrp (Over.mk (𝟙 S)) n) =>
          σ (a.level.sections i)) ((map_pow ρ e k).trans hρ)
        exact h }
  have hα := α.eq_refl_of_field_of_cubicFieldEmbedding cubicFieldEmbedding hgpos hd hMn hnK
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by
    apply Aut.ext
    exact congrArg PolarizedIso.abelianIso hα⟩

end Langlands.AbelianScheme.PolarizedFiniteLevel
