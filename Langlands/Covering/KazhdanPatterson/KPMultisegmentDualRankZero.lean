import Langlands.Covering.KazhdanPatterson.KPMultisegmentContragredientStatement
import Langlands.Representation.Aubert.General.AlternatingOperator
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Langlands.Representation.CuspidalSupport.QuasicuspidalEmbeddingProof
import Langlands.Representation.Classification.OrderedMultisegmentHeadReduction

/-! # Multisegment contragredients in degree zero -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Classification
open NormalizedTwoCocycle.Extension (inl projection range_inl_eq_ker_projection)

attribute [local instance] trivialCoefficientAction

universe u

private theorem isIrreducibleSocle_self
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (h : ρ.IsIrreducible) : IsIrreducibleSocle ρ ρ := by
  let _ := h
  refine ⟨h, Representation.IntertwiningMap.id ρ, fun _ _ he => he, ?_⟩
  intro W _ _ π hπ j hj
  haveI := CuspidalSupport.QuasicuspidalEmbedding.nontrivial_of_isIrreducible π hπ
  have hj0 : j ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    exact hv (hj (by rw [h0]; rfl))
  have hs := (Representation.IsIrreducible.surjective_or_eq_zero j).resolve_right hj0
  rw [LinearMap.range_eq_top.mpr hs]
  exact (LinearMap.range_eq_top.mpr Function.surjective_id).symm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "σ" => (fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

/-- The empty enumeration has total degree zero. -/
def KPMultisegmentOrdering.empty : KPMultisegmentOrdering.{u, u} hn hA K H c D ε 0 := ⟨0, Fin.elim0, by simp⟩

private theorem length_eq_zero (χ : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D χ 0) : d.length = 0 := by
  by_contra h
  let i : Fin d.length := ⟨0, Nat.pos_of_ne_zero h⟩
  have hi : (d.segments i).val.degree ≤ ∑ j, (d.segments j).val.degree :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (d.segments j).val.degree) (Finset.mem_univ i)
  rw [d.degree_sum] at hi
  exact (d.segments i).val.degree_pos.not_ge hi

private theorem inl_surjective_rank_zero : Function.Surjective (inl (σ 0)) := by
  intro x
  have h : projection (σ 0) x = 1 := by
    apply Units.ext
    ext i
    exact Fin.elim0 i
  have hx : x ∈ (projection (σ 0)).ker := h
  rw [← range_inl_eq_ker_projection] at hx
  exact hx

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The multisegment contragredient identities in degree zero reduce to duality of
one-dimensional genuine representations of the coefficient group. -/
theorem kpMultisegmentContragredient_rank_zero :
    KPMultisegmentContragredientAtRank hn hA K H c D ε 0 := by
  let _ : TopologicalSpace (σ 0).Extension := (D 0).topology
  let _ : IsTopologicalGroup (σ 0).Extension := (D 0).isTopologicalGroup
  have hsurj := inl_surjective_rank_zero K H c
  let _ : LocallyCompactSpace (GeneralLinear 0 F) := LocalFieldTopology.generalLinear_locallyCompactSpace F 0
  let _ : LocallyCompactSpace (σ 0).Extension := (D 0).locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear 0 F) := LocalFieldTopology.generalLinear_nonarchimedean F 0
  let _ : NonarchimedeanGroup (σ 0).Extension := (D 0).nonarchimedeanGroup
  have hline {χ : FaithfulCoefficientCharacter (rootsOfUnity n F)}
      (X : KPGenuineSmoothRep.{u, u} (σ 0) (D 0).topology χ) (hX : X.obj.IsIrreducible) :
      Module.rank ℂ X.obj = 1 := by
    let _ := CuspidalSupport.QuasicuspidalEmbedding.nontrivial_of_isIrreducible X.obj.representation hX
    obtain ⟨v, hv⟩ := exists_ne (0 : X.obj)
    let L : Subrepresentation X.obj.representation :=
      ⟨ℂ ∙ v, fun g w hw => by
        obtain ⟨a, rfl⟩ := hsurj g
        rw [X.property]
        exact Submodule.smul_mem _ _ hw⟩
    have ht : L = ⊤ := (hX.eq_bot_or_eq_top L).resolve_left (by
      intro h
      have hm : v ∈ L.toSubmodule := Submodule.mem_span_singleton_self v
      rw [h] at hm
      exact hv ((Submodule.mem_bot ℂ).mp hm))
    have hspan : ℂ ∙ v = ⊤ := congrArg Subrepresentation.toSubmodule ht
    have hvdim : Module.finrank ℂ (ℂ ∙ v) = 1 := finrank_span_singleton hv
    rw [hspan, finrank_top] at hvdim
    exact Module.rank_eq_one_iff_finrank_eq_one.mpr hvdim
  have hdual (X : KPGenuineSmoothRep.{u, u} (σ 0) (D 0).topology ε) (hX : X.obj.IsIrreducible) :
      X.contragredient.obj.IsIrreducible := by
    let _ : Module.Finite ℂ X.obj := Module.finite_of_finrank_eq_succ (n := 0)
      (Module.rank_eq_one_iff_finrank_eq_one.mp (hline X hX))
    have ha : X.obj.IsAdmissible := ⟨X.obj.isSmooth, fun _ => inferInstance⟩
    exact (SmoothRep.isIrreducible_contragredient_iff
      (Aubert.General.compactOpenCofinal_of_nonarchimedean (σ 0).Extension) X.obj ha).mpr hX
  have hchar (ω : Subgroup.center (σ 0).Extension →* ℂˣ)
      (X : KPGenuineSmoothRep.{u, u} (σ 0) (D 0).topology ε)
      (hX : HasScalarCharacter X.obj.representation (Subgroup.center (σ 0).Extension).subtype ω) :
      HasScalarCharacter X.contragredient.obj.representation (Subgroup.center (σ 0).Extension).subtype ω⁻¹ := by
    intro z ℓ
    change SmoothDual X.obj.representation at ℓ
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change ℓ.val (X.obj.representation z.val⁻¹ v) = (ω⁻¹ z : ℂ) • ℓ.val v
    have h : X.obj.representation z.val⁻¹ v = (ω z⁻¹ : ℂ) • v := hX z⁻¹ v
    rw [h, map_smul, map_inv, MonoidHom.inv_apply]
  unfold KPMultisegmentContragredientAtRank
  dsimp only
  intro d hd
  have hd0 := length_eq_zero hn hA K H c D ε d
  let d₀ := KPMultisegmentOrdering.empty hn hA K H c D ε.inverse
  have hrel : d.multisegment.IsContragredient d₀.multisegment := by
    have he : d.multisegment = 0 := Multiset.card_eq_zero.mp (by
      simpa only [KPMultisegmentOrdering.multisegment, Multiset.coe_card, List.length_ofFn] using hd0)
    rw [KPMultisegment.IsContragredient, he]
    simp [KPMultisegmentOrdering.multisegment, KPMultisegmentOrdering.empty, d₀]
  refine ⟨⟨d₀, hrel, fun i => Fin.elim0 i⟩, ?_⟩
  intro d' hd' ω
  have hd'0 := length_eq_zero hn hA K H c D ε.inverse d'
  refine ⟨?_, ?_, ?_⟩
  · simp [KPMultisegmentOrdering.IsCompatible, hd0, hd'0,
      FaithfulCoefficientCharacter.inverse, MonoidHom.inv_apply]
  · intro Z hZ
    obtain ⟨_, Q, hQ, hZ⟩ := hZ
    rcases hQ with ⟨hpos, _⟩ | ⟨_, _, hQ⟩
    · omega
    obtain ⟨hi, j, hj, _⟩ := hZ
    have hZc : HasScalarCharacter Z.obj.representation (Subgroup.center (σ 0).Extension).subtype ω := by
      intro z v
      apply hj
      rw [j.isIntertwining, hQ z, map_smul]
    have hv := hdual Z hi
    exact ⟨hd'.2, Z.contragredient, Or.inr ⟨hd'0, hline _ hv, hchar ω Z hZc⟩,
      isIrreducibleSocle_self hv⟩
  · intro L hL
    obtain ⟨_, Q, hQ, hL⟩ := hL
    rcases hQ with ⟨hpos, _⟩ | ⟨_, _, hQ⟩
    · omega
    obtain ⟨hi, q, hq, _⟩ := hL
    have hLc : HasScalarCharacter L.obj.representation (Subgroup.center (σ 0).Extension).subtype ω := by
      intro z v
      obtain ⟨w, rfl⟩ := hq v
      rw [← q.isIntertwining, hQ z, map_smul]
    have hv := hdual L hi
    exact ⟨hd'.2, L.contragredient, Or.inr ⟨hd'0, hline _ hv, hchar ω L hLc⟩,
      Classification.isIrreducibleHead_self _ hv⟩

end Langlands.KazhdanPatterson
