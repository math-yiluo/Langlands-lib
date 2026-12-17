import Langlands.Ngo.Hitchin.CameralFibre
import Langlands.Ngo.Hitchin.FramedValueSum

/-! # Weight sums for the geometric fibres of the split cameral family -/

noncomputable section
universe u v w z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open CommRingCat (ofHom)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Ngo.Hitchin.FramedFibre

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {A : Over (Spec (.of k))}
    {R T C : Over X.left} {Ω : Type u} [Field Ω]
    {Θ : Type w} [Group Θ] {τ : EtaleRightTorsor X.left Θ}

private lemma frame_surjective (s : τ.F.obj (op R))
    (hs : ∀ U : Over X.left, Function.Bijective fun f : U ⟶ R => τ.F.map f.op s) :
    Surjective R.hom := by
  constructor
  intro x
  obtain ⟨𝒰, h𝒰⟩ := τ.locally_nonempty
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  obtain ⟨r, -⟩ := (hs (Over.mk (𝒰.f i))).surjective (h𝒰 i).some
  exact ⟨r.left y, congrArg (fun f => f y) (Over.w r)⟩

variable [Smooth X.hom] (rs : C.left.Opens) (a : Parameter X C A)

/-- Specialize the regular parameter to a field-valued point. -/
abbrev special (b : Spec (.of Ω) ⟶ (regularBase X rs a).left) :=
  let U := regularBase X rs a
  let z : Over.mk (b ≫ U.hom) ⟶ U := Over.homMk b rfl
  (Over.pullback X.hom).map z ≫ regularParameter X rs a

/-- The projected support of a normalization quotient on one realization of
the geometric fibre suffices for all choices of local values. -/
theorem fibre_sum [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    [QuasiCompact X.hom] [IsFinite R.hom] [Etale R.hom] [Finite Θ]
    {ι : Type v} [Finite ι] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {P : RootDatum ι M N} [P.IsReduced] (β : P.Base) (hk : GoodCharacteristic k β)
    {act : Θ →* P.Aut} {H : GroupScheme X.left} (σ : SchemeAction H T)
    (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left] [Etale (π.left ∣_ rs)]
    (hπ : σ.IsInvariant π) (s : τ.F.obj (op R)) (F : DeckSections R H (weylAction act))
    (hs : ∀ U : Over X.left, Function.Bijective fun f : U ⟶ R => τ.F.map f.op s)
    (ht : ∀ θ : Θ, τ.F.map (F.deck θ).asIso.hom.op s =
      τ.act s (LocallyConstant.const R.left θ⁻¹))
    [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ (regularBase X rs a).left) :
    let U := regularBase X rs a
    ∃ J : Finset (Over.mk (b ≫ U.hom) ⟶ X), ∀ I : Finset (Over.mk (b ≫ U.hom) ⟶ X), J ⊆ I →
      ∀ m : (Over.mk (b ≫ U.hom) ⟶ X) → ℕ, (∀ x, IsValue σ π F (special rs a b) x (m x)) →
      cameralDelta X rs a σ π hπ R F (deckCharacterAction act) Ω b = ∑ i : I, m i := by
  intro U
  let := (Spec.preimage (b ≫ U.hom)).hom.toAlgebra
  have hΩ : GoodCharacteristic Ω β := by
    unfold GoodCharacteristic at hk ⊢
    rwa [← Algebra.ringChar_eq k Ω]
  have : Surjective R.hom := frame_surjective s hs
  obtain ⟨hN, hr, hdim⟩ := splitCameralFibre_geometry X rs a π R Ω b
  let ρ := splitCameralFamilyAction X rs a σ π hπ R F
  obtain ⟨Z, ξ, hξ, μ, hμ, he⟩ := splitCameralFibre_realized X rs a π R Ω b ρ (deckCharacterAction act)
  obtain ⟨y, t, h⟩ := coordinates X σ π F hπ rs a b
  obtain ⟨J, hJ⟩ := value_sum β hΩ s hs ht h hdim hξ μ hμ (fibreAction_hom _ ρ Ω b)
  exact ⟨J, fun I hI m hm => he.trans (hJ I hI m hm)⟩

end Langlands.Ngo.Hitchin.FramedFibre
