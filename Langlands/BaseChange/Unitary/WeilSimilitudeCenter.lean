import Langlands.BaseChange.Unitary.WeilSimilitudeDiagram
import Langlands.BaseChange.Unitary.SplitBlockCenter
import Langlands.GroupScheme.RelativeLevi.BlockCenterDescent

/-! # The centre of a Weil restriction of block similitudes -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.GroupScheme.AffineWeil

open BlockPointModel Langlands.Algebra.SeparableTensor

variable (k K Ω : Type u) [CommRing k] [CommRing K] [CommRing Ω]
  [Algebra k K] [Algebra k Ω] [Module.Finite k K] [Module.Projective k K]
  [Finite (K →ₐ[k] Ω)] (hsplit : Function.Bijective (embeddingEvaluation k K Ω))
  {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

local notation "q₀" a => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))

include hsplit in
theorem center_represented [QuasiCompact (algebraBaseMap k Ω)] [Flat (algebraBaseMap k Ω)]
    [Surjective (algebraBaseMap k Ω)] (f : H ⟶ G)
    (hf : ∀ a : K →ₐ[k] Ω, IsSchemeTheoreticCenter ((GroupScheme.baseChange (q₀ a)).map f)) :
    (center (groupScheme k K G)).IsRepresentedBy (map k K f) := by
  apply center_represented_of_fpqc (algebraBaseMap k Ω)
  let e := (Finite.equivFin (K →ₐ[k] Ω)).symm
  exact (isPointProduct_of_iso _ e (embeddingProductIsoOfBijective k K Ω hsplit G)).center_represented
    (isPointProduct_of_iso _ e (embeddingProductIsoOfBijective k K Ω hsplit H))
    (fun a => factorProjection_naturality k K Ω hsplit f (e a))
    (fun a => (hf (e a)).isRepresentedBy)

end Langlands.GroupScheme.AffineWeil

namespace Langlands.BaseChange.Unitary.PartnerProjection

open GroupScheme Langlands.GeneralLinear AdjointPattern Langlands.Algebra.SeparableTensor

variable {W : Type u} [Fintype W] [DecidableEq W] {bar : W → W} {n : ℕ}
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  {c : ∀ w, E (bar w) →ₐ[R] E w}
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  {κ : W → Type u} [∀ w, Fintype (κ w)] (b : ∀ w, Module.Basis (κ w) R (E w))
  (B : W → BlockShape n) (hB : ∀ w, B (bar w) = (B w).reverse)
  {A S : Type u} [CommRing A] [CommRing S] [Algebra A R] [Algebra A S]
  [Module.Finite A R] [Module.Free A R] [Algebra.Etale A R]
  [IsDomain S] [Module.Flat A S]
  {i : W} [Algebra A (E i)] [IsScalarTower A R (E i)] [IsDomain (E i)]
  [Algebra.IsIntegral A (E i)] [Algebra.Etale R (E i)]

attribute [local instance] diagonal_affine diagonal_finiteType

variable {m : ℕ} (hm : ∀ w, (B w).length = m)

local notation "ι₀" => blockScalarHom B hB hm c hc b

private theorem center_square {X : Scheme.{u}} {G H G₁ H₁ : GroupScheme X}
    {f : H ⟶ G} {g : H₁ ⟶ G₁} (e : H ≅ H₁) (a : G ≅ G₁) (h : f ≫ a.hom = e.hom ≫ g)
    (hg : IsSchemeTheoreticCenter g) : IsSchemeTheoreticCenter f := by
  have he := hg.iso_comp e
  rw [← h] at he
  have he' := he.comp_iso a.symm
  rwa [Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] at he'

private theorem center_of_projection (P : PartnerProjection c) : IsSchemeTheoreticCenter ι₀ :=
  ⟨blockScalar_closed B hB hm c hc b, P.range_blockScalar hc b B hB hm⟩

set_option maxHeartbeats 1000000 in
theorem center_baseChange (D : Type u) [CommRing D] [Algebra R D]
    (P : PartnerProjection (E := fun w => D ⊗[R] E w) (bar := bar)
      (baseChangePartnerConj bar c D)) :
    IsSchemeTheoreticCenter ((GroupScheme.baseChange (Spec.algebraMap R D)).map ι₀) := by
  exact center_square ((diagonal bar m).baseChangeIso c hc b D)
    ((blocks B hB).baseChangeIso c hc b D) (baseChangeIso_blockScalar B hB hm c hc b D)
    (center_of_projection (E := fun w => D ⊗[R] E w) (baseChangePartnerConj_involutive bar c hc D)
      (fun w => (b w).baseChange D) B hB hm P)

/-- The expected central inclusion over the base of restriction of scalars. -/
def weilBlockScalarHom (A : Type u) [CommRing A] [Algebra A R] [Module.Finite A R]
    [Module.Free A R] :
    (AffineWeil.commGroupScheme A R (diagonalGroup c hc b m).toGrp).toGrp ⟶
      AffineWeil.groupScheme A R ((blocks B hB).group c hc b) :=
  AffineWeil.map A R ι₀

set_option maxHeartbeats 1800000 in
theorem weilCenter [Module.Finite A S] [Algebra.Etale A S]
    (ht : ScalarTrace c) (hne : ∃ x : ∀ w, E w, x i ≠ c i (x (bar i)))
    (hf : Function.Injective (algebraMap R (E i))) (hs : Function.Injective (algebraMap A S))
    (he : Algebra.IsFiniteSplit S (S ⊗[A] E i)) (hr : Algebra.IsFiniteSplit S (S ⊗[A] R)) :
    (center (AffineWeil.groupScheme A R ((blocks B hB).group c hc b))).IsRepresentedBy
      (weilBlockScalarHom hc b B hB hm A) := by
  have := finite_maps_to_domain A R S
  have : Etale (algebraBaseMap A S) := (HasRingHomProperty.Spec_iff (P := @Etale)).2
    (RingHom.etale_algebraMap.2 inferInstance)
  have : Surjective (algebraBaseMap A S) :=
    ⟨(RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite A S)).to_isIntegral.comap_surjective hs⟩
  refine AffineWeil.center_represented A R S (splitEmbeddingEquiv hr).bijective ι₀ ?_
  intro φ
  let := φ.toRingHom.toAlgebra
  obtain ⟨ψ,hψ⟩ := exists_injective_over_of_split hf hs he φ
  obtain ⟨x,hx⟩ := hne
  exact center_baseChange hc b B hB hm S (Classical.choice
    (nonempty_of_unramified ht ψ ⟨x, hψ.ne hx⟩))

end Langlands.BaseChange.Unitary.PartnerProjection
