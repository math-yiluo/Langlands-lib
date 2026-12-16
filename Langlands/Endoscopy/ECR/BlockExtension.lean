import Langlands.Endoscopy.ECR.TwistedExtension
import Langlands.Endoscopy.TwistedAubert.GLChainProof

/-! # The pinned involution on a normalized Jacquet module -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open GeneralLinear Aubert.ActualCutComplex Aubert.General.GroupTransport TwistedAubert
universe u v w

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (D : E.TopologicalData)
    {n : ℕ} (B : BlockShape n) (θ : MulAut (GeneralLinear n E.Carrier))

/-- Action on the product Levi and the two compatibilities needed on the quotient. -/
structure BlockTwist where
  levi : MulAut (B.Levi E.Carrier)
  embedding : ∀ m, B.leviEmbedding E.Carrier (levi m) = θ (B.leviEmbedding E.Carrier m)
  radical : ∀ u ∈ B.unipotentSubgroup E.Carrier, θ u ∈ B.unipotentSubgroup E.Carrier
  half : ∀ m, D.leviHalfModulus B (levi m) = D.leviHalfModulus B m

namespace BlockTwist

/-- Restrict the ambient twist and return to product coordinates. -/
def ofMatches (τ : letI := D.topology; GeneralLinear n E.Carrier ≃ₜ* GeneralLinear n E.Carrier)
    (h : Matches D τ) (s : Cuts n) (hs : reflect s = s) :
    letI := D.topology; BlockTwist D (shape s) τ.toMulEquiv := by
  letI := D.topology
  have hM := h.levi s
  have hU := h.radical s
  rw [hs] at hM hU
  let e := (shape s).leviEquiv E.Carrier
  let f := (e.trans (subgroupEquiv τ hM).toMulEquiv).trans e.symm
  have hf (m) : (shape s).leviEmbedding E.Carrier (f m) =
      τ ((shape s).leviEmbedding E.Carrier m) :=
    congrArg Subtype.val (e.apply_symm_apply (subgroupEquiv τ hM (e m)))
  refine ⟨f, hf, fun u hu => (hU u).mp hu, ?_⟩
  intro m
  have ht : ∃ hp : ∀ g : GeneralLinear n E.Carrier,
      g ∈ (shape (reflect s)).parabolic E.Carrier ↔ τ g ∈ (shape s).parabolic E.Carrier,
      ∀ b, D.parabolicHalfModulus (shape s) (subgroupEquiv τ hp b) =
        D.parabolicHalfModulus (shape (reflect s)) b := ⟨h.parabolic s, h.half s⟩
  rw [hs] at ht
  obtain ⟨hp,hh⟩ := ht
  have he := hh ((shape s).leviInParabolic E.Carrier m)
  rw [D.parabolicHalfModulus_section] at he
  rw [← D.parabolicHalfModulus_section, ← he]
  exact congrArg _ (Subtype.ext (hf m))

/-- For the pinned conjugate inverse transpose the cut symmetry suffices. -/
def pinned {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : letI := D.topology; Continuous σ)
    (s : Cuts n) (hs : reflect s = s) : BlockTwist D (shape s) (glTwist σ n hσ) := by
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  exact ofMatches D (glTwistContinuous σ n hσ hc)
    ((glChain.{u,v,0}.2 p E D F σ hσ n hc).2.1) s hs

variable {D B θ} (H : BlockTwist D B θ)

theorem involutive (hθ : Function.Involutive θ) : Function.Involutive H.levi := by
  intro m
  apply (B.leviEquiv E.Carrier).injective
  apply Subtype.ext
  change B.leviEmbedding E.Carrier (H.levi (H.levi m)) = B.leviEmbedding E.Carrier m
  rw [H.embedding, H.embedding, hθ]

variable {V : Type w} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GeneralLinear n E.Carrier) V} (T : TwistedExtension θ ρ)

/-- On radical coinvariants the operator is `[v] ↦ [T v]`. -/
def onQuotient : Module.End ℂ (B.JacquetModule ρ) :=
  let e := B.jacquetModuleEquiv ρ
  let U := B.unipotentSubgroup E.Carrier
  let q := Jacquet.lift ρ U (Jacquet.mk ρ U ∘ₗ T.op.toLinearMap) (by
    intro u
    apply LinearMap.ext
    intro v
    change Jacquet.mk ρ U (T.op (ρ u v)) = Jacquet.mk ρ U (T.op v)
    rw [T.intertwine]
    exact Jacquet.mk_apply_subgroup ρ U ⟨θ u, H.radical u u.property⟩ (T.op v))
  e.symm.toLinearMap ∘ₗ q ∘ₗ e.toLinearMap

@[simp] theorem onQuotient_mk (v : V) :
    H.onQuotient T (B.jacquetMk ρ v) = B.jacquetMk ρ (T.op v) := rfl

theorem onQuotient_involutive : Function.Involutive (H.onQuotient T) := by
  intro x
  obtain ⟨v,rfl⟩ := B.jacquetMk_surjective ρ x
  rw [onQuotient_mk, onQuotient_mk, T.involutive]

/-- The extension of the normalized Jacquet action for the actual product Levi. -/
def jacquet : TwistedExtension H.levi (D.normalizedJacquet B ρ) where
  op := LinearEquiv.ofInvolutive (H.onQuotient T) (H.onQuotient_involutive T)
  involutive := H.onQuotient_involutive T
  intertwine := by
    intro m x
    obtain ⟨v,rfl⟩ := B.jacquetMk_surjective ρ x
    change H.onQuotient T _ = D.normalizedJacquet B ρ (H.levi m) (H.onQuotient T _)
    rw [D.normalizedJacquet_mk_eq_inv_halfModulus, onQuotient_mk,
      D.normalizedJacquet_mk_eq_inv_halfModulus, H.half, H.embedding, Units.smul_def,
      map_smul, onQuotient_mk, T.intertwine]
    rfl

@[simp] theorem jacquet_mk (v : V) :
    (H.jacquet T).op (B.jacquetMk ρ v) = B.jacquetMk ρ (T.op v) := rfl

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GeneralLinear n E.Carrier) W}

/-- An equivariant quotient square remains equivariant after Jacquet restriction. -/
theorem jacquet_map (A : TwistedExtension θ π) (q : ρ.IntertwiningMap π)
    (h : ∀ v, A.op (q v) = q (T.op v)) (x : B.JacquetModule ρ) :
    (H.jacquet A).op (D.normalizedJacquetMap B q x) =
      D.normalizedJacquetMap B q ((H.jacquet T).op x) := by
  obtain ⟨v,rfl⟩ := B.jacquetMk_surjective ρ x
  exact congrArg (B.jacquetMk π) (h v)

theorem jacquet_surjective (q : ρ.IntertwiningMap π) (hq : Function.Surjective q) :
    Function.Surjective (D.normalizedJacquetMap B q) := by
  intro x
  obtain ⟨w,rfl⟩ := B.jacquetMk_surjective π x
  obtain ⟨v,rfl⟩ := hq w
  exact ⟨B.jacquetMk ρ v, rfl⟩

end BlockTwist
end Langlands.Endoscopy.ECR
