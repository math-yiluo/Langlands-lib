import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionStatement
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylRepresentativeEquiv

/-! # Gluing pointwise Weyl comparisons on coherent orbit sections -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Plancherel Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  (m : LeviModel p) (m' : LeviModel q) (d : CompactData p)
  (hP : torusCentralizer i ≤ p.levi)
  (n : CompactLift (p := p) (q := q) hP d.compact)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))

set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "Ω" => UnitaryOrbitRepresentative m.normCharacters π
set_option hygiene false in
local notation "πg" => conjugateBase hP K n π
set_option hygiene false in
local notation "Ωg" => UnitaryOrbitRepresentative m'.normCharacters πg
set_option hygiene false in
local notation "Aconj" => conjugateRepresentative hP K n m m' π

/-- The equivalence of orbit representatives is induced by literal Levi pullback. -/
private def representativeEquiv : Ω ≃ Ωg :=
  Equiv.ofBijective Aconj (conjugateRepresentative_bijective hP K n m m' π)

variable (T : ComparisonFamily m d hP n π) (hb : ∀ A : Ω, Function.Bijective (T A))

/-- Apply the fiber equivalences and reindex by conjugation of representatives. -/
def orbitSectionEquiv : OrbitSections m π ≃ₗ[ℂ] OrbitSections m' πg :=
  (LinearEquiv.piCongrRight fun A => LinearEquiv.ofBijective (T A).toLinearMap (hb A)).trans
    (LinearEquiv.piCongrLeft ℂ (fun B : Ωg => orbitFiber B.val)
      (representativeEquiv m m' d hP n π))

/-- Evaluation at a conjugate representative is the original fiber comparison. -/
theorem orbitSectionEquiv_apply (v : OrbitSections m π) (A : Ω) :
    orbitSectionEquiv m m' d hP n π T hb v (Aconj A) = T A (v A) :=
  Equiv.piCongrLeft_apply_apply (fun B : Ωg => orbitFiber B.val)
    (representativeEquiv m m' d hP n π) (fun B => T B (v B)) A

/-- The inverse applies the inverse fiber map at the conjugate representative. -/
theorem orbitSectionEquiv_symm_apply (w : OrbitSections m' πg) (A : Ω) :
    (orbitSectionEquiv m m' d hP n π T hb).symm w A =
      (LinearEquiv.ofBijective (T A).toLinearMap (hb A)).symm (w (Aconj A)) :=
  rfl

/-- Equivariance after pullback along an isomorphism implies equivariance on
all source Levi points. -/
private theorem conjugateInducingEquiv_surjective (A B : Ω) :
    Function.Surjective (conjugateInducingEquiv m d hP n π (A := A) (B := B)) := by
  intro a
  let e := leviPullback hP K n
  let b : A.val.obj.representation.Equiv B.val.obj.representation :=
    Representation.Equiv.mk a.toLinearEquiv fun x => by
      obtain ⟨y, rfl⟩ := e.surjective x
      exact a.isIntertwining' y
  refine ⟨b, Representation.Equiv.ext ?_⟩
  rfl

local notation "Coherent" => coherentProductInducedOrbitSections

/-- A natural bijective fiber comparison preserves and reflects coherence. -/
theorem orbitSectionEquiv_coherent_iff (hN : InducingNaturality m d hP n π T)
    (v : OrbitSections m π) :
    orbitSectionEquiv m m' d hP n π T hb v ∈
        Coherent m'.normCharacters πg (decomposition q) (isClosed_radical q) ↔
      v ∈ Coherent m.normCharacters π (decomposition p) (isClosed_radical p) := by
  have ev := orbitSectionEquiv_apply m m' d hP n π T hb v
  constructor
  · intro h A B a
    let b := conjugateInducingEquiv m d hP n π a
    let R := productInducedCoefficientTransport (decomposition q) (isClosed_radical q) b
    apply (hb B).1
    exact (ev B).symm.trans ((h (Aconj A) (Aconj B) b).trans
      ((congrArg R (ev A)).trans (hN A B a (v A)).symm))
  · intro h C E b
    obtain ⟨A, rfl⟩ := (conjugateRepresentative_bijective hP K n m m' π).2 C
    obtain ⟨B, rfl⟩ := (conjugateRepresentative_bijective hP K n m m' π).2 E
    obtain ⟨a, rfl⟩ := conjugateInducingEquiv_surjective m d hP n π A B b
    let R := productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
      (conjugateInducingEquiv m d hP n π a)
    exact (ev B).trans ((congrArg (T B) (h A B a)).trans
      ((hN A B a (v A)).trans (congrArg R (ev A).symm)))

/-- The compact restriction used to define smoothness of an orbit section. -/
def orbitCompactRestriction {p₀ : SemistandardSpectralIndex i}
    (m₀ : LeviModel p₀) (d₀ : CompactData p₀)
    (π₀ : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p₀)) :
    OrbitSections m₀ π₀ →ₗ[ℂ]
      ((Fin (rationalImageRank m₀.scheme) → Circle) →
        ProductInducedCompactPicture (decomposition p₀) d₀.compact π₀.obj) :=
  have := (isClosed_parabolic p₀).locallyCompactSpace
  (productInducedFamilyRestriction m₀.normCharacters m₀.unitaryCoordinates.toMulEquiv
    (decomposition p₀) d₀.compact (isClosed_parabolic p₀) d₀.isCompact
    m₀.continuous_normCharacters d₀.projection_continuous (isClosed_radical p₀)
    d₀.factorization π₀.obj).toLinearMap.comp
    (productInducedOrbitPullback m₀.normCharacters π₀ m₀.unitaryCoordinates.toMulEquiv
      (decomposition p₀) (isClosed_radical p₀))

section ParameterFiber

variable {p₀ : SemistandardSpectralIndex i}
  (m₀ : LeviModel p₀) (d₀ : CompactData p₀)
  (π₀ : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p₀))
  (z : Fin (rationalImageRank m₀.scheme) → Circle)

set_option hygiene false in
local notation "A₀" => unitaryOrbitParameterRepresentative m₀.normCharacters π₀
  m₀.unitaryCoordinates.toMulEquiv z

/-- The fixed compact chart on the actual fiber of a literal unitary twist. -/
def parameterFiberCompactEquiv :
    orbitFiber (A₀).val ≃ₗ[ℂ]
      ProductInducedCompactPicture (decomposition p₀) d₀.compact π₀.obj :=
  have := (isClosed_parabolic p₀).locallyCompactSpace
  (productInducedCompactEquiv m₀.normCharacters (decomposition p₀) d₀.compact
    (isClosed_parabolic p₀) d₀.isCompact m₀.continuous_normCharacters
    d₀.projection_continuous (isClosed_radical p₀) d₀.factorization
    (unitaryTorusParameter m₀.normCharacters m₀.unitaryCoordinates.toMulEquiv z) π₀.obj).toLinearEquiv

/-- Compact restriction reads the orbit value of the literal parameter
representative in its fixed compact chart. -/
theorem orbitCompactRestriction_apply (v : OrbitSections m₀ π₀) :
    orbitCompactRestriction m₀ d₀ π₀ v z =
      parameterFiberCompactEquiv m₀ d₀ π₀ z (v A₀) :=
  rfl

/-- Coherence permits evaluation of the compact restriction using an
equivalent representative and its actual inducing transport. -/
theorem orbitCompactRestriction_apply_of_equiv (v : OrbitSections m₀ π₀)
    (hv : v ∈ Coherent m₀.normCharacters π₀ (decomposition p₀) (isClosed_radical p₀))
    (A : UnitaryOrbitRepresentative m₀.normCharacters π₀)
    (a : A.val.obj.representation.Equiv (A₀).val.obj.representation) :
    orbitCompactRestriction m₀ d₀ π₀ v z =
      parameterFiberCompactEquiv m₀ d₀ π₀ z
        (productInducedCoefficientTransport (decomposition p₀) (isClosed_radical p₀) a (v A)) :=
  (orbitCompactRestriction_apply m₀ d₀ π₀ z v).trans
    (congrArg (parameterFiberCompactEquiv m₀ d₀ π₀ z) (hv A A₀ a))

end ParameterFiber

variable (d' : CompactData q)

/-- Preservation and reflection of smoothness in the fixed compact pictures
restricts the pointwise comparison to a realizing smooth section equivalence. -/
theorem exists_realizes_of_compactRestriction (hN : InducingNaturality m d hP n π T)
    (hS : ∀ v : OrbitSections m π,
      v ∈ Coherent m.normCharacters π (decomposition p) (isClosed_radical p) →
      (orbitCompactRestriction m' d' πg (orbitSectionEquiv m m' d hP n π T hb v) ∈
          finiteSmoothFamilies _ _ ↔
        orbitCompactRestriction m d π v ∈ finiteSmoothFamilies _ _)) :
    ∃ L, Realizes m m' d d' hP n π T L := by
  let S := orbitSectionEquiv m m' d hP n π T hb
  have hmem (v : OrbitSections m π) :
      S v ∈ smoothOrbitSections m' d' πg ↔ v ∈ smoothOrbitSections m d π := by
    change (S v ∈ Coherent m'.normCharacters πg (decomposition q) (isClosed_radical q) ∧
        orbitCompactRestriction m' d' πg (S v) ∈ finiteSmoothFamilies _ _) ↔
      (v ∈ Coherent m.normCharacters π (decomposition p) (isClosed_radical p) ∧
        orbitCompactRestriction m d π v ∈ finiteSmoothFamilies _ _)
    have hC := orbitSectionEquiv_coherent_iff m m' d hP n π T hb hN v
    exact ⟨fun h => ⟨hC.mp h.1, (hS v (hC.mp h.1)).mp h.2⟩,
      fun h => ⟨hC.mpr h.1, (hS v h.1).mpr h.2⟩⟩
  have hmap : (smoothOrbitSections m d π).map S.toLinearMap =
      smoothOrbitSections m' d' πg := by
    ext w
    rw [Submodule.mem_map_equiv]
    exact (S.apply_symm_apply w ▸ hmem (S.symm w)).symm
  refine ⟨S.ofSubmodules _ _ hmap, fun v A => heq_of_eq ?_⟩
  exact orbitSectionEquiv_apply m m' d hP n π T hb v.val A

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
