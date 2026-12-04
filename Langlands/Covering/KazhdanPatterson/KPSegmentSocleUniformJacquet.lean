import Langlands.Covering.KazhdanPatterson.KPSegmentWordScalarsStandard
import Langlands.Covering.KazhdanPatterson.KPUniformSocleFullWord
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCuspidality
import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality

/-! # The uniform Jacquet module of a segment socle, given adjacent reducibility -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "Iₛ" => BlockShape.leviRootSubsetEquiv Δ.degree Δ.shape
local notation "hBₛ" => kpRootShape_leviRootSubsetEquiv Δ.degree Δ.shape
local notation "eₛ" => kpShapeLeviEquiv (G Δ.degree) (D Δ.degree) Iₛ hBₛ

set_option maxHeartbeats 4000000 in
/-- For a segment of positive step with irreducible quasicuspidal base, the normalized Jacquet
module along the uniform shape of a strong socle of the induction of a segment tensor is
equivalent to that tensor, provided the relative induction of the tensor to every adjacent
merge is reducible. -/
theorem KPSegment.socle_uniformJacquet_nonempty_equiv [NeZero n]
    (hstep : 0 < Δ.exponent)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
      (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (τ : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion Δ.shape (G Δ.degree)) ε)
    (hτ : IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
      Δ.factors ω τ)
    (hred : letI := (D Δ.degree).topology; ∀ k (hk : k + 1 < Δ.length),
      ¬ ((kpLeviInduction (G Δ.degree) (D Δ.degree) hn
        (kpUniform_roots_subset_adjacentMerge Δ.rank_pos hk)).obj
          (SmoothRep.pullback eₛ τ.obj)).IsIrreducible)
    (Z : letI := (D Δ.degree).topology; GenuineSmoothRep.{u, u, u} (inl (G Δ.degree)) ε)
    (hZ : letI := (D Δ.degree).topology; Classification.IsIrreducibleSocle
      ((kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj τ).obj.representation
      Z.obj.representation) :
    letI := (D Δ.degree).topology
    Nonempty (((kpNormalizedJacquet (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj Z).obj.representation.Equiv
      τ.obj.representation) := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  let : IsTopologicalGroup (G Δ.degree).Extension := (D Δ.degree).isTopologicalGroup
  -- the inducing representation on the root-subset Levi
  have hAirr : (SmoothRep.pullback eₛ τ.obj).IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ.obj.representation
      (eₛ).toMulEquiv).mpr hτ.1
  have hFactors : ∀ i : Fin Δ.shape.length,
      letI := (D (Δ.shape.size i)).topology
      IsKPQuasicuspidal (G (Δ.shape.size i)) (D (Δ.shape.size i)) hn
        (Δ.factors i).obj.representation := fun i =>
    IsKPQuasicuspidal.realPowerTwist (G Δ.rank) (D Δ.rank) hn _ hquasi _
  have hCus : IsKPStandardCuspidal (G Δ.degree) (D Δ.degree) hn Iₛ (SmoothRep.pullback eₛ τ.obj) :=
    isKPStandardCuspidal_of_shape (G Δ.degree) (D Δ.degree) hn Iₛ hBₛ τ.obj
      (kpMetaplecticTensor_quasicuspidal (hτ := hτ) (hFactors := hFactors))
  -- separating central elements
  obtain ⟨α, β, zC, hα, hβ₀, hβ₁, hW, hcomm⟩ :=
    Δ.exists_blockScalarStandard hn hA K H c D ε hstep hbase m ω τ hτ
  obtain ⟨hz, hf, hfz, hgy, hgswap, hgsep⟩ := exists_word_separation_of_blockScalars
    (fun e => (kpUniformWord Δ.rank_pos (G Δ.degree) (D Δ.degree)
      (SmoothRep.pullback eₛ τ.obj) e).representation) zC hα hβ₀ hβ₁ hW
  have hy : ∀ k (hk : k + 1 < Δ.length) (g : kpStandardLevi (G Δ.degree)
      (BlockShape.leviRootSubsetEquiv Δ.degree (BlockShape.adjacentMerge Δ.shape k hk))),
      Subgroup.inclusion (kpStandardLevi_mono (G Δ.degree)
          (kpUniform_roots_subset_adjacentMerge Δ.rank_pos hk))
          (centralWordTest zC (singletonWordWeight Δ.length k) : kpStandardLevi (G Δ.degree) Iₛ) * g =
        g * Subgroup.inclusion (kpStandardLevi_mono (G Δ.degree)
          (kpUniform_roots_subset_adjacentMerge Δ.rank_pos hk))
          (centralWordTest zC (singletonWordWeight Δ.length k) : kpStandardLevi (G Δ.degree) Iₛ) := by
    intro k hk g
    have hc := centralWordTest_commute zC (singletonWordWeight Δ.length k)
      (g : (G Δ.degree).Extension) (fun i hw => by
        have hi : ¬ (i.val = k ∨ i.val = k + 1) := fun hi => hw (by simp [singletonWordWeight, hi])
        exact hcomm k hk i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) g)
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inclusion]
    exact hc.eq.symm
  -- the strong socle on the root-subset side
  let eW := kpWholeLeviEquiv (G Δ.degree) (D Δ.degree)
  have hZ' : Classification.IsIrreducibleSocle
      ((kpLeviInduction (G Δ.degree) (D Δ.degree) hn (Finset.subset_univ Iₛ)).obj
        (SmoothRep.pullback eₛ τ.obj)).representation
      (SmoothRep.pullback eW Z.obj).representation :=
    (hZ.comp_groupMulEquiv eW.toMulEquiv).of_equiv
      (SmoothRep.equivOfIso (kpNormalizedInductionShapeIso (G Δ.degree) (D Δ.degree) hn ε Iₛ
        hBₛ τ))
  obtain ⟨φ⟩ := kpUniformSocle_jacquet_nonempty_equiv Δ.rank_pos (G Δ.degree) (D Δ.degree) hn
    (SmoothRep.pullback eₛ τ.obj) hAirr hCus _ hz _ hf hfz
    (fun k _ => (centralWordTest zC (singletonWordWeight Δ.length k) : kpStandardLevi (G Δ.degree) Iₛ))
    hy (fun k _ => geometricWordScalar α β (singletonWordWeight Δ.length k))
    (fun k _ e v => hgy k e v) hgswap hgsep hred _ hZ'
  let eJ := SmoothRep.equivOfIso (kpNormalizedJacquetShapeIso (G Δ.degree) (D Δ.degree) hn ε Iₛ
    hBₛ Z)
  exact ⟨equivOfCompMulEquiv (eₛ).toMulEquiv (eJ.trans φ)⟩

end Langlands.KazhdanPatterson
