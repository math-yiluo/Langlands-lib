import Langlands.ClassFieldTheory.Local.WeilReciprocityExistenceProof
import Langlands.Correspondence.HenniartCandidatePairBaseChangeStatement
import Langlands.Correspondence.UnramifiedReciprocityBridge
import Langlands.Global.Factors.HenniartCompositeOperationWeil
import Langlands.VirtualRepresentation.DescentProof
import Langlands.VirtualRepresentation.ExactInductionTwist
import Langlands.VirtualRepresentation.Weil.ExactOperations

/-!
# Linear comparison of two candidates for cyclic base change

For a cyclic prime-degree step `M/L`, a map `Ch` of supercuspidal classes and
isomorphisms `Φ_L` and `Φ_M` of sublattices over `L` and `M`,
`candidatePairCompatibleSubmodule` is the `ℤ`-submodule of the domain of `Φ_L`
on which the two equations of `IsCandidatePairBaseChangeCompatible` hold with a
witness in the domain of `Φ_M`: the restriction to `W_M` of the exact Weil class
is the exact class of the witness, and the additive extension of `Ch` sends the
full automorphic image to the full automorphic image of the witness. No
finite-factoring condition is imposed.

`isCandidatePairBaseChangeCompatible_of_exact_cover` recovers
`IsCandidatePairBaseChangeCompatible` on the classes factoring through a finite
quotient from coverage of their exact classes, by injectivity of exact
realization on the unitary Weil lattice.
`exists_mem_candidatePairCompatibleSubmodule_unramifiedTwist` shows that the
submodule is stable under the unramified twist of modulus-one parameter `z`, the
upper witness being twisted by `z ^ f(M|L)`. It uses the twist clause of
`LatticeMap.OperationProperties` (the Library's form of Henniart 2000, 3.8 (a))
for the unramified field character, identified with the unramified Weil
character by geometric reciprocity, and the extension
`cyclicBaseChangeLatticeMap_unramifiedTwist` of `IsUnramifiedTwistEquivariant`
from classes to supercuspidal lattices. Henniart 2000, 3.7, obtains the local
induced representations of his construction up to an unramified twist.
-/

noncomputable section

set_option autoImplicit false

universe uK uW uV uQ

namespace Langlands.Henniart.Numerical

open Langlands.Correspondence Langlands.VirtualRepresentation ExactGrothendieckGroup
open Langlands.Weil.Local

variable {p : ℕ} [Fact p.Prime]

/-- The class formula for unramified twist equivariance extends to the integral
supercuspidal lattices, keeping the residue degree in the upper twist. -/
theorem cyclicBaseChangeLatticeMap_unramifiedTwist
    (S : CyclicPrimeStep.{uK} p) (Ch : CyclicBaseChangeMap.{uK, uV} S)
    (hCh : IsUnramifiedTwistEquivariant S Ch) (z : ℂˣ)
    (x : PadicSupercuspidal.Lattice.{uK, uV} S.base) :
    cyclicBaseChangeLatticeMap S Ch (PadicSupercuspidal.unramifiedTwistLatticeEquiv S.base z x) =
      PadicSupercuspidal.unramifiedTwistLatticeEquiv S.top (z ^ S.residueDegree)
        (cyclicBaseChangeLatticeMap S Ch x) := by
  let z' := z ^ S.residueDegree
  have h (k : ℕ) (π : SupercuspidalAutomorphicClass.{uK, uV} S.base k.succPNat) :
      cyclicBaseChangeLatticeMap S Ch (generator (⟨k.succPNat, π⟩ : PadicSupercuspidal.Basis S.base)) =
        ((Ch k π).map (fun a => generator
          (⟨a.1.succPNat, a.2⟩ : PadicSupercuspidal.Basis S.top))).sum := by
    rw [cyclicBaseChangeLatticeMap, extend_generator]
    rfl
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single b m =>
    have hx : Finsupp.single b m = m • generator b := by simp [generator]
    rw [hx]
    simp only [map_smul, PadicSupercuspidal.unramifiedTwistLatticeEquiv_generator]
    congr 1
    rcases b with ⟨n, π⟩
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, k.succPNat = n := ⟨n.natPred, PNat.succPNat_natPred n⟩
    change cyclicBaseChangeLatticeMap S Ch
      (generator (⟨k.succPNat, supercuspidalUnramifiedTwist S.base k z π⟩ :
        PadicSupercuspidal.Basis S.base)) = _
    rw [h, h, hCh, Multiset.map_map]
    change _ = (PadicSupercuspidal.unramifiedTwistLatticeEquiv S.top z').toLinearMap
      (((Ch k π).map (fun a => generator
        (⟨a.1.succPNat, a.2⟩ : PadicSupercuspidal.Basis S.top))).sum)
    rw [map_multiset_sum, Multiset.map_map]
    congr 2
    funext a
    exact (PadicSupercuspidal.unramifiedTwistLatticeEquiv_generator S.top z'
      (⟨a.1.succPNat, a.2⟩ : PadicSupercuspidal.Basis S.top)).symm

variable (S : CyclicPrimeStep.{uK} p) (Ch : CyclicBaseChangeMap.{uK, uV} S)
  {WL : Submodule ℤ (LocalWeil.UnitaryLattice.{uK, uW} S.base)}
  {AL : Submodule ℤ (PadicSupercuspidal.UnitaryLattice.{uK, uV} S.base)}
  {WM : Submodule ℤ (LocalWeil.UnitaryLattice.{uK, uW} S.top)}
  {AM : Submodule ℤ (PadicSupercuspidal.UnitaryLattice.{uK, uV} S.top)}
  (ΦL : WL ≃ₗ[ℤ] AL) (ΦM : WM ≃ₗ[ℤ] AM)

local notation "R" => continuousRestrict (extensionWeilMap S.base S.top S.embedding)
local notation "X[" K "]" =>
  LinearMap.comp (LocalWeil.realizeExact K) (LocalWeil.includeUnitary K)
local notation "Y[" K ", " T "]" => LinearMap.comp (PadicSupercuspidal.includeUnitary K)
  (LinearMap.comp (Submodule.subtype _) (LinearEquiv.toLinearMap T))

/-- The submodule of the bottom candidate domain on which restriction has a
lift to the top domain and the two automorphic images agree after base change. -/
def candidatePairCompatibleSubmodule : Submodule ℤ WL where
  carrier := {x | ∃ y : WM,
    R (X[S.base] x.val) = X[S.top] y.val ∧
      cyclicBaseChangeLatticeMap S Ch (Y[S.base, ΦL] x) = Y[S.top, ΦM] y}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro x x' ⟨y, hWy, hAy⟩ ⟨y', hWy', hAy'⟩
    exact ⟨y + y', by simp only [Submodule.coe_add, map_add, hWy, hWy'],
      by simp only [map_add, hAy, hAy']⟩
  smul_mem' := by
    rintro m x ⟨y, hWy, hAy⟩
    exact ⟨m • y, by simp only [Submodule.coe_smul, map_smul, hWy],
      by simp only [map_smul, hAy]⟩

/-- Coverage in the exact Weil group gives candidate compatibility on the
finite-factoring lattice, by injectivity of exact realization. -/
theorem isCandidatePairBaseChangeCompatible_of_exact_cover
    {Q : Type uQ} [Group Q] [Finite Q] (q : Field.absoluteGaloisGroup S.base.Carrier →* Q)
    (hcover : ∀ x : WL, x.val ∈ LocalWeil.unitaryFiniteFactoringSupported S.base q →
      X[S.base] x.val ∈ (candidatePairCompatibleSubmodule S Ch ΦL ΦM).map
        (X[S.base].comp WL.subtype)) :
    IsCandidatePairBaseChangeCompatible S Ch q ΦL ΦM := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hcover x hx
  have hxy : y = x := Subtype.ext
    (Weil.realizeExact_includeUnitary_injective (localWeilGroup S.base) hyx)
  exact hxy ▸ hy

/-- The twist clause of `LatticeMap.OperationProperties`, applied to the field
character `a ↦ z ^ ord a` and the geometric Weil reciprocity of `K`: the domain
of `T` is closed under the unramified Weil twist of modulus-one parameter `z`,
and `T` carries it to the unramified supercuspidal twist of parameter `z`. -/
theorem exists_unitaryUnramifiedTwist_of_operationProperties
    (K : PadicField.{uK} p)
    {W : Submodule ℤ (LocalWeil.UnitaryLattice.{uK, uW} K)}
    {A : Submodule ℤ (PadicSupercuspidal.UnitaryLattice.{uK, uV} K)}
    {T : W ≃ₗ[ℤ] A}
    (hT : LatticeMap.OperationProperties K T) (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) (x : W) :
    ∃ x' : W, x'.val = LocalWeil.unitaryUnramifiedTwistLatticeEquiv K z hz x.val ∧
      Y[K, T] x' = PadicSupercuspidal.unramifiedTwistLatticeEquiv K z (Y[K, T] x) := by
  obtain ⟨e, he, -⟩ := LocalClassField.geometricWeilReciprocityExistenceUniqueness
    p K K.canonicalTopologicalData
  let χ := K.canonicalTopologicalData.unramifiedCharacterContinuous z
  have hχ : ∀ a, ‖(χ a : ℂ)‖ = 1 :=
    K.canonicalTopologicalData.norm_unramifiedCharacter z hz
  have hw : LocalFactor.RankOne.weilCharacter K e χ = localUnramifiedCharacter K z := by
    apply ContinuousMonoidHom.ext
    intro w
    change z ^ K.canonicalTopologicalData.ord (reciprocityHom K e w : K.Carrier) =
      z ^ localDegreeInt K w
    rw [ord_reciprocityHom K he]
  obtain ⟨hmem, heq⟩ := (hT.2.2.2 e he χ hχ).1 x
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · change LocalWeil.unitaryTwistLatticeEquiv K (LocalFactor.RankOne.weilCharacter K e χ) _ x.val =
      LocalWeil.unitaryUnramifiedTwistLatticeEquiv K z hz x.val
    exact LinearEquiv.congr_fun (Weil.unitaryTwistLatticeEquiv_congr hw _ _) _
  · change PadicSupercuspidal.includeUnitary K (T ⟨_, hmem⟩).val = _
    rw [heq]
    exact PadicSupercuspidal.includeUnitary_unramifiedTwist K z hz (T x).val

/-- A comparison of two lattice elements persists under a modulus-one
unramified twist of the bottom element and the corresponding upper twist. -/
theorem exists_mem_candidatePairCompatibleSubmodule_unramifiedTwist
    (hCh : IsUnramifiedTwistEquivariant S Ch)
    (hL : LatticeMap.OperationProperties S.base ΦL)
    (hM : LatticeMap.OperationProperties S.top ΦM)
    (x : WL) (hx : x ∈ candidatePairCompatibleSubmodule S Ch ΦL ΦM)
    (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) :
    ∃ x' ∈ candidatePairCompatibleSubmodule S Ch ΦL ΦM,
      (x' : WL).val = LocalWeil.unitaryUnramifiedTwistLatticeEquiv S.base z hz x.val := by
  obtain ⟨y, hW, hA⟩ := hx
  let z' := z ^ S.residueDegree
  have hz' : ‖(z' : ℂ)‖ = 1 := by simp [z', hz]
  obtain ⟨x', hx', hAx⟩ :=
    exists_unitaryUnramifiedTwist_of_operationProperties S.base hL z hz x
  obtain ⟨y', hy', hAy⟩ :=
    exists_unitaryUnramifiedTwist_of_operationProperties S.top hM z' hz' y
  refine ⟨x', ⟨y', ?_, ?_⟩, hx'⟩
  · change R (X[S.base] x'.val) = X[S.top] y'.val
    rw [hx', hy']
    have exactTwist (K : PadicField.{uK} p) (t : ℂˣ) (ht : ‖(t : ℂ)‖ = 1)
        (a : LocalWeil.UnitaryLattice.{uK, uW} K) :
        X[K] (LocalWeil.unitaryUnramifiedTwistLatticeEquiv K t ht a) =
          continuousTwist (localUnramifiedCharacter K t) (X[K] a) :=
      Weil.ExactExpansion.unitaryTwist rfl _ _
    rw [exactTwist, exactTwist, continuousRestrict_continuousTwist, hW]
    have he : (localUnramifiedCharacter S.base z).comp
        (extensionWeilMap S.base S.top S.embedding) = localUnramifiedCharacter S.top z' :=
      ContinuousMonoidHom.ext (localUnramifiedCharacter_extensionWeilMap S.base S.top S.embedding z)
    rw [he]
  · change cyclicBaseChangeLatticeMap S Ch (Y[S.base, ΦL] x') = Y[S.top, ΦM] y'
    rw [hAx, hAy, cyclicBaseChangeLatticeMap_unramifiedTwist S Ch hCh, hA]

end Langlands.Henniart.Numerical
