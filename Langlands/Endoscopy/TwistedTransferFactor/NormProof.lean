import Langlands.Endoscopy.TwistedTransferFactor.Norm
import Langlands.Endoscopy.TwistedTransferFactor.SetupProof
import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer

universe u
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {θ : G ≅ G} {β : H ≅ H}

/-- Twisted conjugation of the target point leaves the set of matches unchanged. -/
theorem classImage_conj (N : NormChart θ β) (γH y : rationalPoints H) :
    classImage N ((rationalTwist β).conj y γH) = classImage N γH := by
  ext p
  constructor
  · rintro ⟨t, x, z, hp, h⟩
    exact ⟨t, x, z * y⁻¹, hp, by rw [TwistedSpace.conj_mul, h,
      SimultaneousTransfer.TwistedSpace.conj_inv_conj]⟩
  · rintro ⟨t, x, z, hp, h⟩
    exact ⟨t, x, z * y, hp, by rw [TwistedSpace.conj_mul, h]⟩

/-- The class image is saturated under twisted conjugation at the source. -/
theorem conj_mem_classImage {N : NormChart θ β} {γH : rationalPoints H}
    {p : rationalPoints G} (h : p ∈ classImage N γH) (x : rationalPoints G) :
    (rationalTwist θ).conj x p ∈ classImage N γH := by
  obtain ⟨t, z, y, hp, hγ⟩ := h
  exact ⟨t, z * x, y, by rw [TwistedSpace.conj_mul, hp], hγ⟩

theorem geometricNorm : GeometricNormStatement.{u} := by
  intro K _ _ _ G H _ _ θ β N hw γH
  have hH := ((torusReduction H β N.Q N.e' (SplitPinning.Iso.refl N.Q)
    N.central.symm).2 γH).1
  have hu := normClass G H θ β N hw γH
  refine ⟨?_, classImage_conj N γH, ?_⟩
  · constructor
    · rintro ⟨_, t, _, y, _, hγ⟩
      exact hH.mpr ⟨N.ξPoints t, y, hγ⟩
    · intro h
      obtain ⟨u, y, hy⟩ := hH.mp h
      obtain ⟨t, rfl⟩ := N.onto u
      exact ⟨_, t, 1, y, rfl, hy⟩
  · intro p hp
    have hG : PreservesPair θ p := by
      obtain ⟨t, x, _, hx, _⟩ := hp
      exact ((torusReduction G θ N.P N.e N.a N.pinned).2 p).1.mpr ⟨t, x, hx⟩
    refine ⟨hG, ?_, ?_⟩
    · ext q
      constructor
      · exact hu p q hp
      · rintro ⟨x, rfl⟩
        exact conj_mem_classImage hp x
    · constructor
      · rintro ⟨q, hq, _, hc⟩
        obtain ⟨x, hx⟩ := hu q p hq hp
        exact ⟨hG, hx ▸ commutative_conj (rationalTwist θ) q x hc⟩
      · exact fun h => ⟨p, hp, h⟩

omit [IsAffineHom G.X.hom] in
/-- The pair criterion commutes with scalar extension of the automorphism and point. -/
theorem stronglyRegular_iff (θ : G ≅ G) (p : rationalPoints G) :
    StronglyRegular θ p ↔ GeometricallyStrong ((GroupScheme.baseChange (toAlgebraicClosure K)).mapIso θ)
      (baseChangeBasePoint (toAlgebraicClosure K) G p) := by
  simp only [StronglyRegular, GeometricallyStrong, TwistedSemisimple, PreservesPair,
    adjointAt, Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom]

theorem normClasses : NormStatement.{u} := by
  refine ⟨geometricNorm, ?_⟩
  intro F _ _ G H _ _ θ β N hw γH
  let b := toAlgebraicClosure F
  have h := geometricNorm _ _ _ _ N hw (baseChangeBasePoint b H γH)
  constructor
  · rintro γH' ⟨y, hy⟩
    unfold normFiber
    rw [← hy, h.2.1 y]
  · intro hs
    rcases Set.eq_empty_or_nonempty (normFiber N γH) with he | ⟨p, hp⟩
    · exact Or.inl he
    obtain ⟨_, hclass, hstrong⟩ := h.2.2 (baseChangeBasePoint b G p) hp
    refine Or.inr ⟨p, (stronglyRegular_iff θ p).mpr (hstrong.mp hs), ?_⟩
    ext q
    change baseChangeBasePoint b G q ∈ classImage N (baseChangeBasePoint b H γH) ↔ _
    rw [hclass]
    rfl

end Langlands.Endoscopy.TwistedTransferFactor
