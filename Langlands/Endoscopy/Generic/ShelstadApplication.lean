import Langlands.Endoscopy.Generic.Shelstad
import Langlands.Representation.Archimedean.SmoothHilbert
import Langlands.Endoscopy.Generic.Conjecture

/-! # Archimedean specialization with a fixed Whittaker datum -/

namespace Langlands.Endoscopy.Generic
open Langlands.Archimedean
open scoped Manifold ContDiff

/-- Spectral normalization for the continuous packet of a tempered parameter. -/
def ShelstadApplicationStatement.{e} : Prop :=
  ∀
    {F : Type} [Field F] [CharZero F] [TopologicalSpace F]
    {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ 𝔤 M)
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
    (w : WhittakerDatum F G)
    {W : Type*} [Group W] [TopologicalSpace W] {P : TemperedParameter .archimedean W}
    {J : Type*} [Fintype J] [Nonempty J] {S : Type*} [Group S] [Fintype S]
    {C : P.Components S} (d : PacketPairing.{_,_,_,e} C J)
    {E : J → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℂ (E a)]
    (R : ∀ a, G →* (E a →L[ℂ] E a))
    (η : J → S →* ℂˣ) {X : Type*} (t : X → P.centralizer) (Δ : X → J → ℂˣ)
    (_hinj : Function.Injective η) (_hsurj : Function.Surjective (C.proj ∘ t))
    (_hrel : ∀ x a b, η a (C.proj (t x)) / η b (C.proj (t x)) = Δ x a / Δ x b)
    (_hnorm : ∀ x a, IsGeneric I (R a) w.U w.χ → Δ x a = 1)
    (i₀ : J) (_h₀ : IsGeneric I (R i₀) w.U w.χ)
    (_hρ : ∀ a, Nonempty ((d.ρ a).Equiv (rebaseLine η i₀ a))),
    ContinuousConjecture w (fun a => DerivativeSmoothVectors.representation I (R a)) d

end Langlands.Endoscopy.Generic
