import Langlands.Representation.Plancherel.ProductInducedOrbitSections
import Langlands.Representation.Plancherel.ProductCompactPicture
import Langlands.Representation.Jacquet.ProductFactorCompression

/-! # One dimension bound for fixed vectors on all fibers of a unitary orbit -/

noncomputable section

open Langlands.Aubert.General Langlands.Induction Langlands.Jacquet
open scoped TensorProduct NNReal

namespace Langlands.Plancherel

universe uG uI uJ uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G]
  {M : Subgroup G} {I : Type uI} (ν : I → (M →* ℝ≥0ˣ))
  (π : IrreducibleAdmissibleRep.{0, uG, uV} (k := ℂ) (G := M))
  {J : Type uJ} (e : unitaryUnramifiedCharacters ν ≃* (J → Circle))
  {P U : Subgroup G} (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (K : OpenSubgroup G) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection)
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))

/-- The restriction to `K × K` of the product-induced fiber at any
representative of the unitary orbit is equivalent to the fixed compact picture
of `π`. -/
def unitaryOrbitFiberCompactEquiv (A : UnitaryOrbitRepresentative ν π) :
    Representation.Equiv
      ((productInducedCoefficientObject h hU A.val.obj).representation.comp
        (K.prod K).toSubgroup.subtype)
      (productInducedCompactRepresentation h K π.obj) :=
  let T := productInducedCoefficientTransport h hU (unitaryOrbitRepresentativeEquiv ν π e A)
  let T' : Representation.Equiv
      ((productInducedCoefficientObject h hU A.val.obj).representation.comp
        (K.prod K).toSubgroup.subtype)
      ((productInducedCoefficientObject h hU
        (unitaryOrbitParameterRepresentative ν π e
          (unitaryOrbitRepresentativeParameter ν π e A)).val.obj).representation.comp
        (K.prod K).toSubgroup.subtype) :=
    Representation.Equiv.mk T.symm.toLinearEquiv (fun g => T.symm.isIntertwining' (g : G × G))
  T'.trans (productInducedCompactEquiv ν h K hP hK hν hr hU hPK
    (unitaryTorusParameter ν e (unitaryOrbitRepresentativeParameter ν π e A)) π.obj)

/-- The fixed compact subgroup inside `K × K` cut out by `H × H`. -/
abbrev compactProductFixedSubgroup (H : OpenSubgroup G) : Subgroup (K.prod K).toSubgroup :=
  (H.prod H).toSubgroup.comap (K.prod K).toSubgroup.subtype

include hP hK hν hr hPK e in
/-- If the `H × H`-fixed vectors of one fiber are finite-dimensional, then so
are the `H × H`-fixed vectors of the compact picture, and they bound the
dimension of that fiber. -/
theorem finrank_fixedVectors_fiber_le (A : UnitaryOrbitRepresentative ν π)
    (H : OpenSubgroup G) (hHK : H ≤ K)
    [FiniteDimensional ℂ (fixedVectors (productInducedCoefficientObject h hU A.val.obj).representation
      (H.prod H).toSubgroup)] :
    FiniteDimensional ℂ (fixedVectors (productInducedCompactRepresentation h K π.obj)
        (compactProductFixedSubgroup K H)) ∧
      Module.finrank ℂ (fixedVectors (productInducedCoefficientObject h hU A.val.obj).representation
          (H.prod H).toSubgroup) ≤
        Module.finrank ℂ (fixedVectors (productInducedCompactRepresentation h K π.obj)
          (compactProductFixedSubgroup K H)) := by
  let f := unitaryOrbitFiberCompactEquiv ν π e h hU K hP hK hν hr hPK A
  have hTS : (H.prod H).toSubgroup ≤ (K.prod K).toSubgroup := fun x hx => ⟨hHK hx.1, hHK hx.2⟩
  have hfin : FiniteDimensional ℂ (fixedVectors (productInducedCompactRepresentation h K π.obj)
      (compactProductFixedSubgroup K H)) :=
    Module.Finite.of_injective _ (fixedVectorsRestrictInvMap_injective
      (productInducedCoefficientObject h hU A.val.obj).representation
      (K.prod K).toSubgroup _ f (H.prod H).toSubgroup hTS)
  exact ⟨hfin, LinearMap.finrank_le_finrank_of_injective (fixedVectorsRestrictMap_injective
    (productInducedCoefficientObject h hU A.val.obj).representation
    (K.prod K).toSubgroup _ f (H.prod H).toSubgroup)⟩

end Langlands.Plancherel
