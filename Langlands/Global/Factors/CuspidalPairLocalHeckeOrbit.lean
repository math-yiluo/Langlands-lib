import Langlands.Automorphic.CuspidalLocalHeckeOrbit
import Langlands.Global.Factors.CuspidalPairSphericalOutside
import Langlands.Global.Factors.CuspidalPairEisensteinOneplace

/-! # Separate spherical Hecke equations for cuspidal products -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.CuspidalPairEisenstein

open Automorphic FiniteAdelicGL AdelicBlockParabolic ArchimedeanJacquet Oneplace
open Langlands.Unramified Langlands.CompactSplitting CompletionPadic

universe u w w'
variable {F : Type u} [Field F] [NumberField F]
private local instance (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance {n : ℕ} (S : OperatorRealization F n) :
    AddCommGroup S.Space := Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {S : Finset (FinitePlace F)} {v : FinitePlace F}

/-- The local orbit functions of cusp forms fixed by the local maximal compact. -/
def sphericalLocalOrbitSpace (T : CuspidalOperatorRealization F r) (v : FinitePlace F)
    (g : AdelicGL F (r + 1)) : Submodule ℂ (FiniteLocalGL F (r + 1) v → ℂ) :=
  (fixedVectors (T.realization.localRepresentation v) (localIntegral F (r + 1) v).toSubgroup).map
    (cuspidalLocalOrbit T v g)

theorem isSphericalHeckeEigenfunction_of_mem_orbitSpace (P : CuspidalSpectralPresentation.{u,w} T)
    (hI : (P.localComponent v).IsIrreducible) (hA : (P.localComponent v).IsAdmissible)
    (hv : v ∉ P.exceptional) {g : AdelicGL F (r + 1)} {b : FiniteLocalGL F (r + 1) v → ℂ}
    (hb : b ∈ sphericalLocalOrbitSpace T v g) :
    IsSphericalHeckeEigenfunction (padicField v) r (P.spectralSystem.eigenvalues v hv) b := by
  obtain ⟨x, hx, rfl⟩ := hb
  exact P.isSphericalHeckeEigenfunction_localOrbit hI hA hv g (fun h hh => hx ⟨h, hh⟩)

variable {p : FullLevi F (blockShape r t) → ℂ}

/-- Keeping the second argument fixed gives a local orbit in the first realization. -/
theorem fst_mem_orbitSpace (hp : p ∈ sphericalPairSpan T T' S) (hv : v ∉ S)
    (g : AdelicGL F (r + 1)) (g' : AdelicGL F (t + 1)) :
    (fun h => p (leviOf (g * AdelicGL.ofFinite F _ (localInclusion F _ v h)) g')) ∈
      sphericalLocalOrbitSpace T v g := by
  let D : (FullLevi F (blockShape r t) → ℂ) →ₗ[ℂ] (FiniteLocalGL F (r + 1) v → ℂ) :=
    LinearMap.pi fun h => LinearMap.proj (leviOf (g * AdelicGL.ofFinite F _ (localInclusion F _ v h)) g')
  suffices h : sphericalPairSpan T T' S ≤ (sphericalLocalOrbitSpace T v g).comap D from h hp
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨x, hx⟩, ⟨y, _⟩⟩, rfl⟩
  let c := ContinuousRationalFunctions.evaluate F (t + 1)
    ((dualRealization T').realization.toContinuous y) g'
  have he : cuspidalLocalOrbit T v g x ∈ sphericalLocalOrbitSpace T v g :=
    ⟨x, fun k => hx v hv k.val k.property, rfl⟩
  apply Submodule.mem_comap.mpr
  convert (sphericalLocalOrbitSpace T v g).smul_mem c he using 1
  funext h
  exact mul_comm _ _

/-- Keeping the first argument fixed gives a local orbit in the dual realization. -/
theorem snd_mem_orbitSpace (hp : p ∈ sphericalPairSpan T T' S) (hv : v ∉ S)
    (g : AdelicGL F (r + 1)) (g' : AdelicGL F (t + 1)) :
    (fun h => p (leviOf g (g' * AdelicGL.ofFinite F _ (localInclusion F _ v h)))) ∈
      sphericalLocalOrbitSpace (dualRealization T') v g' := by
  let D : (FullLevi F (blockShape r t) → ℂ) →ₗ[ℂ] (FiniteLocalGL F (t + 1) v → ℂ) :=
    LinearMap.pi fun h => LinearMap.proj (leviOf g (g' * AdelicGL.ofFinite F _ (localInclusion F _ v h)))
  suffices h : sphericalPairSpan T T' S ≤ (sphericalLocalOrbitSpace (dualRealization T') v g').comap D from h hp
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨x, _⟩, ⟨y, hy⟩⟩, rfl⟩
  let c := ContinuousRationalFunctions.evaluate F (r + 1) (T.realization.toContinuous x) g
  have he : cuspidalLocalOrbit (dualRealization T') v g' y ∈ sphericalLocalOrbitSpace (dualRealization T') v g' :=
    ⟨y, fun k => hy v hv k.val k.property, rfl⟩
  exact (sphericalLocalOrbitSpace (dualRealization T') v g').smul_mem c he

/-- Both block equations hold after arbitrary constant rescaling and translation of the base point. -/
theorem sphericalPairSpan_localHecke (hp : p ∈ sphericalPairSpan T T' S) (hv : v ∉ S)
    (P : CuspidalSpectralPresentation.{u,w} T) (Q : CuspidalSpectralPresentation.{u,w'} (dualRealization T'))
    (hI : (P.localComponent v).IsIrreducible) (hA : (P.localComponent v).IsAdmissible)
    (hP : v ∉ P.exceptional)
    (hI' : (Q.localComponent v).IsIrreducible) (hA' : (Q.localComponent v).IsAdmissible)
    (hQ : v ∉ Q.exceptional) (g : AdelicGL F (r + 1)) (g' : AdelicGL F (t + 1)) (c : ℂ) :
    let C := fun h k => c * p (leviOf (g * AdelicGL.ofFinite F _ (localInclusion F _ v h))
      (g' * AdelicGL.ofFinite F _ (localInclusion F _ v k)))
    (∀ k, IsSphericalHeckeEigenfunction (padicField v) r (P.spectralSystem.eigenvalues v hP)
      (fun h => C h k)) ∧
    (∀ h, IsSphericalHeckeEigenfunction (padicField v) t (Q.spectralSystem.eigenvalues v hQ) (C h)) := by
  constructor
  · intro k
    exact isSphericalHeckeEigenfunction_of_mem_orbitSpace P hI hA hP
      ((sphericalLocalOrbitSpace T v g).smul_mem c (fst_mem_orbitSpace hp hv g
        (g' * AdelicGL.ofFinite F _ (localInclusion F _ v k))))
  · intro h
    exact isSphericalHeckeEigenfunction_of_mem_orbitSpace Q hI' hA' hQ
      ((sphericalLocalOrbitSpace (dualRealization T') v g').smul_mem c (snd_mem_orbitSpace hp hv
        (g * AdelicGL.ofFinite F _ (localInclusion F _ v h)) g'))

end Langlands.Global.CuspidalPairEisenstein
