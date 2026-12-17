import Langlands.Endoscopy.ECR.JacquetExactTrace

/-! # Symmetric Jacquet restriction through a stable series -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open GeneralLinear MeasureTheory BaseChange HarmonicAnalysis TwistedExtension
universe u v w

namespace TwistedExtension.Exchange
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {θ : MulAut G} {ρ : Representation ℂ G V} {T : TwistedExtension θ ρ}

/-- The signs on the two ordinary summands form an automorphism reversing the twist. -/
theorem exists_anticommuting (e : T.Exchange) :
    ∃ s : ρ.Equiv ρ, ∀ x, s (T.op x) = (-1 : ℂ) • T.op (s x) := by
  let f := e.left.toSubmodule.projection e.right.toSubmodule e.compl -
    e.right.toSubmodule.projection e.left.toSubmodule e.compl.symm
  have hl (x : V) (hx : x ∈ e.left) : f x = x := by
    rw [show f x = _ - _ from LinearMap.sub_apply _ _ x,
      Submodule.projection_apply_of_mem_left e.compl hx,
      Submodule.projection_apply_of_mem_right e.compl.symm hx, sub_zero]
  have hr (x : V) (hx : x ∈ e.right) : f x = -x := by
    rw [show f x = _ - _ from LinearMap.sub_apply _ _ x,
      Submodule.projection_apply_of_mem_right e.compl hx,
      Submodule.projection_apply_of_mem_left e.compl.symm hx, zero_sub]
  have hinv : Function.Involutive f := by
    intro v
    obtain ⟨x,y,rfl,_⟩ := Submodule.existsUnique_add_of_isCompl e.compl v
    rw [map_add, hl _ x.property, hr _ y.property, map_add, map_neg,
      hl _ x.property, hr _ y.property, neg_neg]
  let s : V ≃ₗ[ℂ] V := { f with invFun := f, left_inv := hinv, right_inv := hinv }
  have hcomm : ∀ g, f ∘ₗ ρ g = ρ g ∘ₗ f := by
    intro g
    apply LinearMap.ext
    intro v
    obtain ⟨x,y,rfl,_⟩ := Submodule.existsUnique_add_of_isCompl e.compl v
    simp only [LinearMap.comp_apply, map_add, hl _ x.property, hr _ y.property, map_neg,
      hl _ (e.left.apply_mem_toSubmodule g x.property),
      hr _ (e.right.apply_mem_toSubmodule g y.property)]
  refine ⟨Representation.Equiv.mk s hcomm, fun v => ?_⟩
  change f (T.op v) = (-1 : ℂ) • T.op (f v)
  obtain ⟨x,y,rfl,_⟩ := Submodule.existsUnique_add_of_isCompl e.compl v
  simp only [map_add, hl _ x.property, hr _ y.property, map_neg, neg_one_smul,
    hr _ (e.forward _ x.property), hl _ (e.backward _ y.property), neg_add, neg_neg]

end TwistedExtension.Exchange
namespace SymmetricBlocks

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m : ℕ} {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d)

local notation "P" => Product d m E.Carrier
local notation "θ" => glTwist σ (d+m+d) hσ

variable [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]
    {A : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier)}

theorem jacquetTrace_zero_of_anticommuting (T : TwistedExtension θ A.representation)
    (hf : A.HasFiniteLength) (s : A.representation.Equiv A.representation)
    (hs : ∀ x, s (T.op x) = (-1 : ℂ) • T.op (s x)) : jacquetTrace σ hσ hc hd ν T hf = 0 := by
  have h := jacquetTrace_scale σ hσ hc hd ν T hf T hf s (-1) hs
  rw [neg_one_smul] at h
  exact LinearMap.ext fun x => CharZero.neg_eq_self_iff.mp (LinearMap.congr_fun h.symm x)

theorem jacquetTrace_exchange (T : TwistedExtension θ A.representation)
    (hf : A.HasFiniteLength) (e : T.Exchange) : jacquetTrace σ hσ hc hd ν T hf = 0 := by
  obtain ⟨s,hs⟩ := e.exists_anticommuting
  exact jacquetTrace_zero_of_anticommuting σ hσ hc hd ν T hf s hs

/-- A fixed occurrence contributes its whole Jacquet distribution, including its sign. -/
def fixedJacquetTrace (X : Fixed.{v,w} θ) : Distribution P :=
  jacquetTrace σ hσ hc hd ν X.twist (SmoothRep.hasFiniteLength_of_isIrreducible X.simple)

private theorem trace_step (T : TwistedExtension θ A.representation)
    (S : Subrepresentation A.representation) (hs : T.action S = S) (hf : A.HasFiniteLength) :
    ∃ (hu : (A.subrepresentation S).HasFiniteLength) (hq : (A.quotient S).HasFiniteLength),
      jacquetTrace σ hσ hc hd ν T hf = jacquetTrace σ hσ hc hd ν (T.restrict S hs) hu +
        jacquetTrace σ hσ hc hd ν (T.quotient S hs) hq := by
  let i := SmoothRep.hom (A.subtype S)
  let q := SmoothRep.hom (A.mkQ S)
  have hu : (A.subrepresentation S).HasFiniteLength := hf.of_injective
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ i) (A.subtype_injective S)
  have hq : (A.quotient S).HasFiniteLength := hf.of_surjective
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ q) (A.mkQ_surjective S)
  refine ⟨hu,hq,jacquetTrace_shortExact σ hσ hc hd ν _ _ _ hu hf hq i q
    (A.subtype_injective S) (A.mkQ_surjective S) ?_ (fun _ => rfl) (fun _ => rfl)⟩
  change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
  rw [Submodule.range_subtype,Submodule.ker_mkQ]

private theorem sum_cons {X Y : Type*} [AddCommMonoid Y] (g : X → Y) (x : X) (l : List X) :
    (∑ i : Fin (x :: l).length, g ((x :: l).get i)) =
      g x + ∑ i : Fin l.length, g (l.get i) :=
  Fin.sum_univ_succ (fun i : Fin (l.length + 1) => g ((x :: l).get i))

theorem jacquetTrace_series {T : TwistedExtension θ A.representation}
    {f : List (Fixed.{v,w} θ)} {b : List (Paired.{v,w} θ)} (s : Series A T f b)
    (hf : A.HasFiniteLength) : jacquetTrace σ hσ hc hd ν T hf =
      ∑ i : Fin f.length, fixedJacquetTrace σ hσ hc hd ν (f.get i) := by
  induction s with
  | nil T hz =>
    rw [jacquetTrace_zero_of_anticommuting σ hσ hc hd ν T hf (Representation.Equiv.refl _)
      (fun _ => hz.elim _ _)]
    simp
  | @fixed A T S hs ha hi hq f b tail ih =>
    obtain ⟨hu,hv,h⟩ := trace_step σ hσ hc hd ν T S hs hf
    rw [h, ih hv, sum_cons]
    rfl
  | @paired A T S hs ha e hq f b tail ih =>
    obtain ⟨hu,hv,h⟩ := trace_step σ hσ hc hd ν T S hs hf
    rw [h,jacquetTrace_exchange σ hσ hc hd ν _ hu e,zero_add,ih hv]

variable [MeasurableSpace (GeneralLinear (d+m+d) E.Carrier)]
    [BorelSpace (GeneralLinear (d+m+d) E.Carrier)]
    {η : Measure (GeneralLinear (d+m+d) E.Carrier)} [η.IsHaarMeasure]

/-- Every interpolating Jacquet operator computes the actual trace at finite length. -/
theorem JacquetOperator.onFinite (L : JacquetOperator.{u,v,w} σ hσ hc hd ν η)
    (T : TwistedExtension θ A.representation) (ha : A.IsAdmissible) (hf : A.HasFiniteLength) :
    L.eval (twistedDistribution η A.representation ha T.op.toLinearMap) =
      jacquetTrace σ hσ hc hd ν T hf := by
  obtain ⟨f,b,s⟩ := T.exists_series ha hf
  rw [s.twisted η ha,map_sum,jacquetTrace_series σ hσ hc hd ν s hf]
  exact Finset.sum_congr rfl fun i _ => L.fixed (f.get i)

end SymmetricBlocks
end Langlands.Endoscopy.ECR
