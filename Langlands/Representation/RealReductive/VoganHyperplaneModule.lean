import Langlands.Representation.RealReductive.VoganHyperplaneAction
import Langlands.Automorphic.DifferentialInfiniteFiniteProof
import Langlands.Representation.RealReductive.VoganHomDifferential

/-! # The pair module on finite sequence vectors for a Lie hyperplane -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.Hyperplane
open FiniteVectors
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L M : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K M}
  {i : P.RelativePairHom Q} (D : WeightDenominator Q) (W : ModuleRep.{u,v,w} P)
local notation "S" => ℕ → W.Space

/-- The compact action on all sequence coordinates. -/
def seqGroup : Representation ℂ K (S) where
  toFun k := LinearMap.pi fun n => D.χ k ^ n • (W.groupAction k).comp (LinearMap.proj n)
  map_one' := by
    ext f n
    change D.χ 1 ^ n • W.groupAction 1 (f n) = f n
    rw [map_one,map_one,one_pow,one_smul,Module.End.one_apply]
  map_mul' k l := by
    ext f n
    change D.χ (k*l) ^ n • W.groupAction (k*l) (f n) =
      D.χ k ^ n • W.groupAction k (D.χ l ^ n • W.groupAction l (f n))
    rw [map_mul,map_mul,mul_pow,mul_smul,map_smul,Module.End.mul_apply]

theorem seqGroup_apply (k : K) (f : S) (n : ℕ) :
    seqGroup D W k f n = D.χ k ^ n • W.groupAction k (f n) := rfl

theorem tail_group (k : K) (f : S) :
    tail W (seqGroup D W k f) = D.χ k • seqGroup D W k (tail W f) := by
  funext n
  change D.χ k ^ (n+1) • W.groupAction k (f (n+1)) =
    D.χ k • D.χ k ^ n • W.groupAction k (f (n+1))
  rw [pow_succ',mul_smul]

abbrev space := (FiniteVectors.subrepresentation (seqGroup D W)).toSubmodule

def group : Representation ℂ K (space D W) :=
  (seqGroup D W).subrepresentation (space D W) fun k _ hf => IsFiniteVector.action hf k

variable {D} (h : Hyperplane i D)

theorem covariance (k : K) (z : M) (f : S) :
    seqGroup D W k (h.act W z f) = h.act W (Q.ad k z) (seqGroup D W k f) := by
  funext n
  induction n generalizing f z with
  | zero =>
    have e (x : L) : Q.ad k (i.lieHom x) = i.lieHom (P.ad k x) := by
      rw [i.map_ad,h.group_id]
    have ey : seqGroup D W k (h.act W D.Y f) = h.act W (Q.ad k D.Y) (seqGroup D W k f) := by
      have e' : D.χ k • h.act W (Q.ad k D.Y) (seqGroup D W k f) =
          D.χ k • seqGroup D W k (h.act W D.Y f) := by
        rw [← LinearMap.smul_apply,← map_smul,D.scale,h.act_Y,h.act_Y,tail_group]
      have hk : D.χ k ≠ 0 := (isUnit_iff_ne_zero.mp ((Group.isUnit k).map D.χ))
      simpa only [inv_smul_smul₀ hk] using congrArg (fun x => (D.χ k)⁻¹ • x) e'.symm
    obtain ⟨⟨x,c⟩,rfl⟩ := h.bijective.2 z
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
      Pi.smul_apply,e,h.act_zero,seqGroup_apply,pow_zero,one_smul,W.isGKModule.2.2.2]
    have he := congrFun ey 0
    simp only [seqGroup_apply,pow_zero,one_smul] at he
    rw [he]
  | succ n ih =>
    have e : ⁅D.Y,Q.ad k z⁆ = D.χ k • Q.ad k ⁅D.Y,z⁆ := by
      rw [Q.ad_lie,← smul_lie,D.scale]
    change tail W (seqGroup D W k (h.act W z f)) n = _
    rw [tail_group,h.act_tail,map_add,Pi.smul_apply,Pi.add_apply,ih,ih,h.act_succ,
      tail_group,e,map_smul,map_smul,LinearMap.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_add]

theorem act_weight (x : L) {c : ℂ} (hc : ⁅D.Y,i.lieHom x⁆ = c • D.Y) (f : S) (n : ℕ) :
    h.act W (i.lieHom x) f n = W.lieAction x (f n) + ((n : ℂ)*c) • f n := by
  induction n generalizing f with
  | zero => simp only [h.act_zero,Nat.cast_zero,zero_mul,zero_smul,add_zero]
  | succ n ih =>
    rw [h.act_succ,ih,hc,map_smul,LinearMap.smul_apply,h.act_Y,Pi.smul_apply,
      Nat.cast_succ,add_mul,one_mul,add_smul,← add_assoc]
    rfl

private theorem eval_induction (U : Submodule ℂ (S)) [FiniteDimensional ℂ U]
    (p : (U →ₗ[ℂ] ℂ) → Prop)
    (he : ∀ (n : ℕ) (l : W.Space →ₗ[ℂ] ℂ), p (l.comp ((LinearMap.proj n).comp U.subtype)))
    (hz : p 0) (ha : ∀ f g, p f → p g → p (f + g)) (hs : ∀ c : ℂ, ∀ f, p f → p (c • f))
    (φ : U →ₗ[ℂ] ℂ) : p φ := by
  let e (i : ℕ × (W.Space →ₗ[ℂ] ℂ)) := i.2.comp ((LinearMap.proj i.1).comp U.subtype)
  have h : φ ∈ Submodule.span ℂ (Set.range e) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro f hf
    have hf0 : f = 0 := by
      apply Subtype.ext
      funext n
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro l
      exact LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hf) (n,l))
    rw [hf0]
    exact Submodule.zero_mem _
  induction h using Submodule.span_induction with
  | mem _ hi => obtain ⟨i,rfl⟩ := hi; exact he _ _
  | zero => exact hz
  | add f g _ _ hf hg => exact ha f g hf hg
  | smul c f _ hf => exact hs c f hf

private theorem continuous_coeff (f : space D W) (φ : (S) →ₗ[ℂ] ℂ) :
    Continuous fun k => φ (seqGroup D W k f.val) := by
  let U := orbitSpan (seqGroup D W) f.val
  let : FiniteDimensional ℂ U := f.property
  let g (k : K) : U := ⟨_,action_mem_orbitSpan _ k f.val⟩
  refine eval_induction W U (fun l => Continuous fun k => l (g k)) ?_ continuous_const
    (fun _ _ ha hb => ha.add hb) (fun c _ ha => continuous_const.mul ha) (φ.comp U.subtype)
  intro n l
  change Continuous fun k => l (D.χ k ^ n • W.groupAction k (f.val n))
  simp only [map_smul,smul_eq_mul]
  exact (D.continuous.pow n).mul (W.isGKModule.2.1 _ _)

private theorem derivative {γ : ℝ → K} {z : M} (hz : Q.IsTangent γ z)
    (f : space D W) (φ : (S) →ₗ[ℂ] ℂ) : HasDerivAt (fun t => φ (seqGroup D W (γ t) f.val))
      (φ (h.act W z f.val)) 0 := by
  let U := orbitSpan (seqGroup D W) f.val ⊔ Submodule.span ℂ {h.act W z f.val}
  let : FiniteDimensional ℂ (orbitSpan (seqGroup D W) f.val) := f.property
  let : FiniteDimensional ℂ U := by unfold U; infer_instance
  let g (t : ℝ) : U := ⟨_,Submodule.mem_sup_left (action_mem_orbitSpan _ (γ t) f.val)⟩
  let a : U := ⟨h.act W z f.val,Submodule.mem_sup_right (Submodule.subset_span rfl)⟩
  refine eval_induction W U (fun l => HasDerivAt (fun t => l (g t)) (l a) 0) ?_
    (hasDerivAt_const _ _) (fun _ _ ha hb => ha.fun_add hb) (fun c _ ha => ha.const_mul c)
    (φ.comp U.subtype)
  intro n l
  obtain ⟨x,hx,rfl⟩ := h.tangent γ z hz
  obtain ⟨h0,c,hc,hd⟩ := D.tangent _ _ hz
  change HasDerivAt (fun t => l (D.χ (γ t) ^ n • W.groupAction (γ t) (f.val n)))
    (l (h.act W (i.lieHom x) f.val n)) 0
  simp only [h.act_weight W x hc,map_smul,smul_eq_mul,map_add]
  have he := (hd.pow n).fun_mul (W.isGKModule.2.2.1 γ x hx (f.val n) l)
  simp only [Pi.pow_apply,h0,map_one,one_pow,Module.End.one_apply,mul_one,one_mul] at he
  rw [add_comm]
  exact he

variable [FiniteDimensional ℂ M]

theorem stable (z : M) (f : S) (hf : f ∈ space D W) : h.act W z f ∈ space D W :=
  isFiniteVector_bilinear_of_covariance (seqGroup D W) (h.act W) z hf
    (fun k => ⟨_,h.covariance W k z f⟩)

def seqLie : M →ₗ⁅ℂ⁆ Module.End ℂ (space D W) where
  toFun z := (h.act W z).restrict (h.stable W z)
  map_add' x y := by ext1 f; exact Subtype.ext (LinearMap.congr_fun (map_add (h.act W) x y) f)
  map_smul' c x := by ext1 f; exact Subtype.ext (LinearMap.congr_fun (map_smul (h.act W) c x) f)
  map_lie' {x y} := LinearMap.ext fun f => Subtype.ext (h.act_lie W x y f.val)

theorem isGKModule : Q.IsGKModule (group D W) (h.seqLie W) := by
  refine ⟨?_,?_,?_,fun k z f => Subtype.ext (h.covariance W k z f.val)⟩
  · intro f
    let j : (group D W).IntertwiningMap (seqGroup D W) :=
      (space D W).subtype.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)
    exact (isFiniteVector_map_iff j Subtype.val_injective f).mp f.property
  · intro f l
    obtain ⟨p,hp⟩ := LinearMap.exists_extend l
    rw [← hp]
    exact continuous_coeff W f p
  · intro γ z hz f l
    obtain ⟨p,hp⟩ := LinearMap.exists_extend l
    rw [← hp]
    exact h.derivative W hz f p

/-- The finite part of the sequence model. -/
def coinduced : ModuleRep.{u,v,w} Q where
  Space := space D W
  groupAction := group D W
  lieAction := h.seqLie W
  isGKModule := h.isGKModule W

end Langlands.Archimedean.HarishChandraPair.Hyperplane
