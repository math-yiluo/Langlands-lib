import Langlands.Representation.Parahoric.Ordered
import Langlands.Representation.Parahoric.Adjunction
import Langlands.Cohomology.Profinite.OpenNormal

/-! # Restriction after induction for an actual product -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.Parahoric.Pair

open CategoryTheory SmoothRep
universe u

variable {G L : Type u} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]
  {ι : L →* G} (D : Pair ι)

/-- The closed product condition, without any requirement on a subgroup basis. -/
def IsProduct : Prop :=
  IsClosed (D.U : Set G) ∧ IsClosed (D.V : Set G) ∧
    Function.Bijective (fun p : D.U × L × D.V => p.1.val * ι p.2.1 * p.2.2.val)

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [IsTopologicalGroup L] [CompactSpace L]

omit [IsTopologicalGroup L] in
/-- The middle coordinate in the product decomposition. -/
theorem exists_middle (h : D.IsProduct) :
    ∃ m : G → L, Continuous m ∧ ∀ (a : D.U) (l : L) (b : D.V),
      m (a.val * ι l * b.val) = l := by
  let : CompactSpace D.U := isCompact_iff_compactSpace.mp h.1.isCompact
  let : CompactSpace D.V := isCompact_iff_compactSpace.mp h.2.1.isCompact
  let e := Equiv.ofBijective _ h.2.2
  have he : Continuous e :=
    (continuous_subtype_val.comp continuous_fst |>.mul (D.cont.comp continuous_snd.fst)).mul
      (continuous_subtype_val.comp continuous_snd.snd)
  let E := he.homeoOfEquivCompactToT2
  exact ⟨fun x => (E.symm x).2.1, E.symm.continuous.snd.fst,
    fun a l b => congrArg (fun p : D.U × L × D.V => p.2.1) (E.symm_apply_apply (a,l,b))⟩

omit [CompactSpace L] in
private theorem locallyConstant_orbit (M : S L) (x : M) :
    IsLocallyConstant (fun l : L => M.representation l x) := by
  obtain ⟨K,hK⟩ := M.isSmooth x
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro l
  refine ⟨(fun y => l⁻¹ * y) ⁻¹' (K : Set L),
    K.isOpen.preimage (continuous_const.mul continuous_id), by simp, ?_⟩
  intro y hy
  have hx : M.representation (l⁻¹ * y) x = x := hK ⟨_,hy⟩
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] using
    congrArg (M.representation l) hx

variable [TotallyDisconnectedSpace G]

/-- Extend a vector to a smooth equivariant function constant on `U V`. -/
theorem exists_seed (h : D.IsProduct) (M : S L) (x : M) :
    ∃ f : (functions ι).obj M, ∀ a ∈ D.U, ∀ b ∈ D.V, ev ι M (a * b) f = x := by
  obtain ⟨m,hm,hmul⟩ := D.exists_middle h
  let f (g : G) := M.representation (m g) x
  have hc : IsLocallyConstant f := (locallyConstant_orbit M x).comp_continuous hm
  have he : ∀ (l : L) (g : G), f (ι l * g) = M.representation l (f g) := by
    intro l g
    obtain ⟨⟨a,t,b⟩,hg⟩ := h.2.2.2 g
    change a.val * ι t * b.val = g at hg
    let a' : D.U := ⟨ι l * a.val * (ι l)⁻¹,
      (Subgroup.mem_normalizer_iff.mp (D.normU l) _).mp a.property⟩
    have heq : ι l * (a.val * ι t * b.val) = a'.val * ι (l * t) * b.val := by
      dsimp only [a']
      simp only [map_mul, mul_assoc, inv_mul_cancel_left]
    unfold f
    rw [← hg, heq, hmul, hmul, map_mul, Module.End.mul_apply]
  obtain ⟨K,hK⟩ := ProfiniteCohomology.exists_openNormalSubgroup_pi_of_isLocallyConstant
    (hc.comp_continuous (continuous_apply () : Continuous (fun z : Unit → G => z ())))
  refine ⟨⟨⟨f, he⟩, K.toOpenSubgroup, ?_⟩, ?_⟩
  · intro k
    apply Subtype.ext
    funext g
    exact (hK (fun _ => g) (fun _ => g * k.val) (fun _ => by
      rw [inv_mul_cancel_left]
      exact k.property)).symm
  · intro a ha b hb
    have h1 := hmul ⟨a,ha⟩ 1 ⟨b,hb⟩
    change M.representation (m (a * b)) x = x
    simp only [map_one, mul_one] at h1
    rw [h1, map_one, Module.End.one_apply]

theorem ind_eval_surjective (h : D.IsProduct) (M : S L) (x : M) :
    ∃ f : D.ind.obj M, ev ι M 1 f.val = x := by
  obtain ⟨f,hf⟩ := D.exists_seed h M x
  refine ⟨hom (onto D.standard M) f, ?_⟩
  change ev ι M 1 (hom (D.standard.app M) f) = x
  rw [standard_apply, map_one, Module.End.one_apply]
  apply map_avg_const
  intro a ha
  rw [ev_action, one_mul]
  apply map_avg_const
  intro b hb
  rw [ev_action]
  exact hf a ha b hb

omit [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup L] [CompactSpace L] in
theorem resInd_eval_injective (h : D.IsProduct) (M : S L) :
    Function.Injective (fun x : D.res.obj (D.ind.obj M) => ev ι M 1 x.val.val) := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  apply ev_ext
  intro g
  obtain ⟨⟨a,l,b⟩,hg⟩ := h.2.2.2 g⁻¹
  change a.val * ι l * b.val = g⁻¹ at hg
  have heq := congrArg Inv.inv hg
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← map_inv, ← mul_assoc] at heq
  have hval (z : D.res.obj (D.ind.obj M)) : ev ι M g z.val.val =
      M.representation l⁻¹ (ev ι M 1 z.val.val) := by
    rw [← heq, mul_assoc, D.ind_leftV M z.val (D.V.inv_mem b.property)]
    have hz := D.res_fixed (D.ind.obj M) z (D.U.inv_mem a.property)
    have hh := congrArg (fun f : D.ind.obj M => ev ι M (ι l⁻¹) f.val) hz
    refine hh.trans ?_
    have h1 := z.val.val.val.property l⁻¹ 1
    rw [mul_one] at h1
    exact h1
  rw [hval, hval]
  exact congrArg (M.representation l⁻¹) hxy

variable [T2Space L] [TotallyDisconnectedSpace L]

theorem rightCounit_bijective (h : D.IsProduct) (M : S L) :
    Function.Bijective (hom (D.rightAdj.counit.app M)) := by
  constructor
  · intro x y hxy
    obtain ⟨a,rfl⟩ := (D.resOp_bijective _).2 x
    obtain ⟨b,rfl⟩ := (D.resOp_bijective _).2 y
    rw [resOp_apply, resOp_apply, rightCounit_apply, rightCounit_apply] at hxy
    rw [D.resInd_eval_injective h M hxy]
  · intro x
    obtain ⟨f,rfl⟩ := D.ind_eval_surjective h M x
    exact ⟨_, D.rightCounit_apply M f⟩

/-- The right adjunction's counit identifies restriction after induction with the identity. -/
def resIndIso (h : D.IsProduct) : D.ind ⋙ D.res ≅ 𝟭 (S L) :=
  NatIso.ofComponents (fun M => SmoothRep.mkIso ((hom (D.rightAdj.counit.app M)).ofBijective
    (D.rightCounit_bijective h M))) (fun _ => D.rightAdj.counit.naturality _)

theorem resIndIso_hom (h : D.IsProduct) : (D.resIndIso h).hom = D.rightAdj.counit := by
  ext M
  rfl

end Langlands.Parahoric.Pair
