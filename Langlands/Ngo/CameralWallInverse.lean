import Langlands.Ngo.CameralWallTransport
import Langlands.Ngo.CameralWallSpecialization
import Langlands.Ngo.ToralCoverFreeProof

/-! # Extending the inverse of the cameral comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open LocalSplitCell
universe u
namespace Langlands.Ngo.Cameral.Wall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    {j : affinePointFunctor (regularCentralizer b ε) ⟶ fixed k p.rootDatum}

local notation "P" => p.rootDatum
local notation "R" => toralInvariants k P
local notation "S" => toralAlgebra k (characterLattice p.torus)
local notation "J" => regularCentralizer b ε
local instance : IsAffineHom (Ga k).X.hom := VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

private def LiftAt (j : affinePointFunctor J ⟶ fixed k P) (d : S) : Prop :=
  ∃ (C : Type u) (_ : CommRing C) (_ : Algebra S C), Module.Flat S C ∧
    (∀ s : S, algebraMap S C d ∣ algebraMap S C s → d ∣ s) ∧
    (letI := Algebra.compHom C (algebraMap R S)
     LocalLift j C)

private theorem lift_at_of_ff {d : S} [(Ideal.span {d}).IsPrime]
    {L : Type u} [CommRing L] [Algebra S L] [Algebra k L] [IsScalarTower k S L]
    [IsLocalization.AtPrime L (Ideal.span {d})]
    {C : Type u} [CommRing C] [Algebra k C] (h : L →ₐ[k] C) (hf : h.toRingHom.FaithfullyFlat)
    (hl : letI := ((h.comp (IsScalarTower.toAlgHom k S L)).comp (R).val).toRingHom.toAlgebra
          LocalLift j C) : LiftAt j d := by
  let := h.toRingHom.toAlgebra
  have : Module.FaithfullyFlat L C := RingHom.faithfullyFlat_algebraMap_iff.mp hf
  let := Algebra.compHom C (algebraMap S L)
  have : IsScalarTower S L C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Flat S L := IsLocalization.flat L (Ideal.span {d}).primeCompl
  refine ⟨C, inferInstance, inferInstance, Module.Flat.trans S L C, detect_atPrime d L C, ?_⟩
  have he : Algebra.compHom C (algebraMap R S) =
      ((h.comp (IsScalarTower.toAlgHom k S L)).comp (R).val).toRingHom.toAlgebra :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [he]
  exact hl

private theorem lift_at (hc : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (hj : IsComparison p b ε j) (i : p.rootIndex) : LiftAt j (toralLinear k (p.rootDatum.root i)) := by
  let d := toralLinear k (p.rootDatum.root i)
  have : (Ideal.span {d}).IsPrime := Ideal.isPrime_span_singleton_of_prime ((toral_primes hc).1 i)
  let L := Localization.AtPrime (Ideal.span {d})
  let x := IsScalarTower.toAlgHom k S L
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  obtain ⟨ξ, hξ⟩ := (e L).surjective x
  have ht : IsToralTangent ξ x := hξ ▸ he L ξ
  obtain ⟨xp, hp, _, hr⟩ := exists_regular p hc b hb i
  have hr' := range_regular_atPrime (b := b) hc i (Lie.targetMapLinear xp k (gaEpsilon k)) hr
    (L := L) (ξ := ξ) ht
  obtain ⟨C, _, _, h, hf, hl⟩ := localLift_of_regular hc hb hχ hε hj (r := i) hp (x := x) ht hr'
  exact lift_at_of_ff (j := j) (d := d) h hf hl

/-- The normalized comparison identifies the regular centralizer with the
root functor once it lands there and is invertible away from the discriminant. -/
theorem inverse_of_landing (hc : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε) (hj : IsComparison p b ε j)
    [IsAffineHom (J).X.hom] [Flat (J).X.hom]
    {H : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom H.X.hom] [Flat H.X.hom]
    (e : H.affinePointFunctor ≅ rootFunctor k P)
    [Module.Flat R S] (hi : IsRegularIso P j) (hm : ∀ A a, j.app A a ∈ rootPoints k P A) :
    IsIso (factor j hm) := by
  have h : ∀ i, LiftAt j (toralLinear k (p.rootDatum.root i)) := lift_at hc hb hχ hε hj
  unfold LiftAt at h
  choose C cr a hC using h
  have : ∀ i, Module.Flat S (C i) := fun i => (hC i).1
  exact factor_iso_of_walls e j hi hm (fun i => ((toral_primes hc).1 i).ne_zero) C
    (fun i => (hC i).2.1) (fun i => (hC i).2.2)

end Langlands.Ngo.Cameral.Wall
