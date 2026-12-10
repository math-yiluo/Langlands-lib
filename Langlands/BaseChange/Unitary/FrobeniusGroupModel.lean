import Langlands.BaseChange.Unitary.FrobeniusCompletionTwist
import Langlands.BaseChange.Unitary.LangProduct

/-!
# Products of completed Frobenius groups
-/

set_option autoImplicit false

open Topology
open Langlands.GroupTheory (LangSurjective)

namespace Langlands.BaseChange.Unitary

universe u v w z

/-- A completed ambient group with an integral subgroup and an embedded group of
quadratic Frobenius fixed points. -/
structure FrobeniusGroupModel (H : Type u) [Group H] [TopologicalSpace H] where
  Ambient : Type v
  Integral : Type w
  [ambientGroup : Group Ambient]
  [integralGroup : Group Integral]
  [ambientTopology : TopologicalSpace Ambient]
  [ambientTopologicalGroup : IsTopologicalGroup Ambient]
  [ambientT2 : T2Space Ambient]
  σ : MulAut Ambient
  σI : MulAut Integral
  integralMap : Integral →* Ambient
  embed : H →* Ambient
  twist : MulAut H
  level : Subgroup H
  regular : H → Prop
  continuous_σ : Continuous σ
  isEmbedding_embed : IsEmbedding embed
  σ_integralMap : ∀ x, σ (integralMap x) = integralMap (σI x)
  σ_embed : ∀ x, σ (embed x) = embed (twist x)
  lang : LangSurjective σI
  lang_sq : LangSurjective (σI ^ 2 : MulAut Integral)
  fixed_iff (x : Ambient) : (σ ^ 2) x = x ↔ x ∈ embed.range
  mem_level_iff (x : H) : embed x ∈ integralMap.range ↔ x ∈ level
  conjugacy_descends {a b : H} (c : Ambient) : MulAut.conj c (embed a) = embed b →
    ∃ h : H, MulAut.conj h a = b
  commute_of_commute_regular {a : H} (ha : regular a) {x y : Ambient} :
    Commute x (embed a) → Commute y (embed a) → Commute x y

namespace FrobeniusGroupModel

attribute [instance] ambientGroup integralGroup ambientTopology ambientTopologicalGroup ambientT2

private def piHom {J : Type*} {A B : J → Type*} [∀ i, Group (A i)] [∀ i, Group (B i)]
    (f : ∀ i, A i →* B i) : (∀ i, A i) →* ∀ i, B i :=
  MonoidHom.pi fun i => (f i).comp (Pi.evalMonoidHom A i)

private theorem mem_range_piHom {J : Type*} {A B : J → Type*}
    [∀ i, Group (A i)] [∀ i, Group (B i)] (f : ∀ i, A i →* B i) (x : ∀ i, B i) :
    x ∈ (piHom f).range ↔ ∀ i, x i ∈ (f i).range := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, rfl⟩
  · intro hx
    choose y hy using hx
    exact ⟨y, funext hy⟩

private theorem langSurjective_prodCongr {A B : Type*} [Group A] [Group B]
    {φ : MulAut A} {ψ : MulAut B} (hφ : LangSurjective φ) (hψ : LangSurjective ψ) :
    LangSurjective (MulEquiv.prodCongr φ ψ) := by
  intro x
  obtain ⟨a, ha⟩ := hφ x.1
  obtain ⟨b, hb⟩ := hψ x.2
  exact ⟨(a, b), Prod.ext ha hb⟩

/-- The coordinatewise product of a family of models. -/
def pi {J : Type z} {H : J → Type u} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (M : ∀ i, FrobeniusGroupModel (H i)) : FrobeniusGroupModel (∀ i, H i) where
  Ambient := ∀ i, (M i).Ambient
  Integral := ∀ i, (M i).Integral
  σ := MulEquiv.piCongrRight fun i => (M i).σ
  σI := MulEquiv.piCongrRight fun i => (M i).σI
  integralMap := piHom fun i => (M i).integralMap
  embed := piHom fun i => (M i).embed
  twist := MulEquiv.piCongrRight fun i => (M i).twist
  level := Subgroup.pi Set.univ fun i => (M i).level
  regular x := ∀ i, (M i).regular (x i)
  continuous_σ := continuous_pi fun i => (M i).continuous_σ.comp (continuous_apply i)
  isEmbedding_embed := IsEmbedding.piMap fun i => (M i).isEmbedding_embed
  σ_integralMap x := funext fun i => (M i).σ_integralMap (x i)
  σ_embed x := funext fun i => (M i).σ_embed (x i)
  lang := langSurjective_pi _ fun i => (M i).lang
  lang_sq := by
    rw [pow_two]
    exact langSurjective_pi _ fun i => by simpa only [pow_two] using (M i).lang_sq
  fixed_iff x := by
    change (fun i => ((M i).σ ^ 2) (x i)) = x ↔ _
    rw [funext_iff, mem_range_piHom]
    exact forall_congr' fun i => (M i).fixed_iff (x i)
  mem_level_iff x := by
    rw [mem_range_piHom, Subgroup.mem_pi]
    simp only [Set.mem_univ, true_implies]
    exact forall_congr' fun i => (M i).mem_level_iff (x i)
  conjugacy_descends c hc := by
    choose h hh using fun i => (M i).conjugacy_descends (c i) (congrFun hc i)
    exact ⟨h, funext hh⟩
  commute_of_commute_regular := by
    intro a ha x y hx hy
    exact funext fun i =>
      ((M i).commute_of_commute_regular (ha i) (congrFun hx.eq i) (congrFun hy.eq i)).eq

/-- The product of two models. -/
def prod {H H' : Type*} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
    (M : FrobeniusGroupModel H) (N : FrobeniusGroupModel H') : FrobeniusGroupModel (H × H') where
  Ambient := M.Ambient × N.Ambient
  Integral := M.Integral × N.Integral
  σ := MulEquiv.prodCongr M.σ N.σ
  σI := MulEquiv.prodCongr M.σI N.σI
  integralMap := M.integralMap.prodMap N.integralMap
  embed := M.embed.prodMap N.embed
  twist := MulEquiv.prodCongr M.twist N.twist
  level := M.level.prod N.level
  regular x := M.regular x.1 ∧ N.regular x.2
  continuous_σ := (M.continuous_σ.comp continuous_fst).prodMk
    (N.continuous_σ.comp continuous_snd)
  isEmbedding_embed := M.isEmbedding_embed.prodMap N.isEmbedding_embed
  σ_integralMap x := Prod.ext (M.σ_integralMap x.1) (N.σ_integralMap x.2)
  σ_embed x := Prod.ext (M.σ_embed x.1) (N.σ_embed x.2)
  lang := langSurjective_prodCongr M.lang N.lang
  lang_sq := by
    rw [pow_two]
    exact langSurjective_prodCongr
      (by simpa only [pow_two] using M.lang_sq) (by simpa only [pow_two] using N.lang_sq)
  fixed_iff x := by
    change ((M.σ ^ 2) x.1, (N.σ ^ 2) x.2) = x ↔ _
    rw [Prod.ext_iff, MonoidHom.range_prodMap, Subgroup.mem_prod]
    exact and_congr (M.fixed_iff x.1) (N.fixed_iff x.2)
  mem_level_iff x := by
    rw [MonoidHom.range_prodMap, Subgroup.mem_prod, Subgroup.mem_prod]
    exact and_congr (M.mem_level_iff x.1) (N.mem_level_iff x.2)
  conjugacy_descends c hc := by
    obtain ⟨x, hx⟩ := M.conjugacy_descends c.1 (congrArg Prod.fst hc)
    obtain ⟨y, hy⟩ := N.conjugacy_descends c.2 (congrArg Prod.snd hc)
    exact ⟨(x, y), Prod.ext hx hy⟩
  commute_of_commute_regular := by
    intro a ha x y hx hy
    exact Prod.ext
      (M.commute_of_commute_regular ha.1 (congrArg Prod.fst hx.eq) (congrArg Prod.fst hy.eq)).eq
      (N.commute_of_commute_regular ha.2 (congrArg Prod.snd hx.eq) (congrArg Prod.snd hy.eq)).eq

/-- Transport the embedded group along a topological group isomorphism. -/
def reindex {H H' : Type*} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
    (M : FrobeniusGroupModel H) (e : H' ≃ₜ* H) : FrobeniusGroupModel H' where
  Ambient := M.Ambient
  Integral := M.Integral
  σ := M.σ
  σI := M.σI
  integralMap := M.integralMap
  embed := M.embed.comp e.toMulEquiv.toMonoidHom
  twist := e.toMulEquiv.trans (M.twist.trans e.symm.toMulEquiv)
  level := M.level.comap e.toMulEquiv.toMonoidHom
  regular x := M.regular (e x)
  continuous_σ := M.continuous_σ
  isEmbedding_embed := M.isEmbedding_embed.comp e.toHomeomorph.isEmbedding
  σ_integralMap := M.σ_integralMap
  σ_embed x := (M.σ_embed (e x)).trans (congrArg M.embed (e.apply_symm_apply _).symm)
  lang := M.lang
  lang_sq := M.lang_sq
  fixed_iff x := by
    rw [M.fixed_iff]
    exact ⟨fun ⟨y, hy⟩ => ⟨e.symm y, (congrArg M.embed (e.apply_symm_apply y)).trans hy⟩,
      fun ⟨y, hy⟩ => ⟨e y, hy⟩⟩
  mem_level_iff x := M.mem_level_iff (e x)
  conjugacy_descends {a b} c hc := by
    obtain ⟨h, hh⟩ := M.conjugacy_descends c hc
    change MulAut.conj h (e a) = e b at hh
    refine ⟨e.symm h, e.injective ?_⟩
    simpa only [MulAut.conj_apply, map_mul, map_inv, e.apply_symm_apply] using hh
  commute_of_commute_regular := by
    intro a ha x y hx hy
    exact M.commute_of_commute_regular ha hx hy

variable {H : Type u} [Group H] [TopologicalSpace H] (M : FrobeniusGroupModel H)

/-- Kottwitz's level for a model of degree two. -/
def kottwitz : KottwitzLevel M.Ambient :=
  KottwitzLevel.ofIntegralGroup M.σ M.σI M.integralMap M.σ_integralMap M.lang M.lang_sq

theorem kottwitz_degree : M.kottwitz.l = 2 := rfl

end FrobeniusGroupModel

end Langlands.BaseChange.Unitary
