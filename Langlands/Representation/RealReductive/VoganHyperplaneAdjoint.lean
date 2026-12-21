import Langlands.Representation.RealReductive.VoganHyperplaneModule

/-! # The sequence model represents coinduction -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.Hyperplane
open FiniteVectors ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L M : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K M}
  {i : P.RelativePairHom Q} {D : WeightDenominator Q} (h : Hyperplane i D)
  {W V : ModuleRep.{u,v,w} P} {T : ModuleRep.{u,v,w} Q}
  {p : T.Space →ₗ[ℂ] W.Space}

/-- Evaluate the given map after each power of the complementary operator. -/
def coeff (D : WeightDenominator Q) (T : ModuleRep.{u,v,w} Q) (p : T.Space →ₗ[ℂ] W.Space) :
    T.Space →ₗ[ℂ] (ℕ → W.Space) :=
  LinearMap.pi fun n => p.comp (T.lieAction D.Y ^ n)

theorem coeff_tail (x : T.Space) :
    tail W (coeff D T p x) = coeff D T p (T.lieAction D.Y x) := by
  funext n
  change p ((T.lieAction D.Y ^ (n+1)) x) = p ((T.lieAction D.Y ^ n) (T.lieAction D.Y x))
  rw [pow_succ,Module.End.mul_apply]

include h in
theorem coeff_group (hk : ∀ k x, p (T.groupAction (i.groupHom k) x) = W.groupAction k (p x))
    (k : K) (x : T.Space) : coeff D T p (T.groupAction k x) = seqGroup D W k (coeff D T p x) := by
  simp only [h.group_id] at hk
  funext n
  induction n generalizing x with
  | zero =>
    rw [seqGroup_apply,pow_zero,one_smul]
    exact hk k x
  | succ n ih =>
    change tail W (coeff D T p (T.groupAction k x)) n = tail W (seqGroup D W k (coeff D T p x)) n
    rw [tail_group,coeff_tail,coeff_tail,← D.move,map_smul,Pi.smul_apply,Pi.smul_apply,ih]

theorem coeff_lie (hl : ∀ a x, p (T.lieAction (i.lieHom a) x) = W.lieAction a (p x))
    (z : M) (x : T.Space) : coeff D T p (T.lieAction z x) = h.act W z (coeff D T p x) := by
  funext n
  induction n generalizing z x with
  | zero =>
    obtain ⟨⟨a,c⟩,rfl⟩ := h.bijective.2 z
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
      Pi.smul_apply,h.act_zero,h.act_Y,coeff_tail]
    exact congrArg (· + c • coeff D T p (T.lieAction D.Y x) 0) (hl a x)
  | succ n ih =>
    have e : T.lieAction D.Y (T.lieAction z x) =
        T.lieAction z (T.lieAction D.Y x) + T.lieAction ⁅D.Y,z⁆ x := by
      rw [LieHom.map_lie,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,
        Module.End.mul_apply,Module.End.mul_apply,add_sub_cancel]
    change tail W (coeff D T p (T.lieAction z x)) n = _
    rw [coeff_tail,e,map_add,Pi.add_apply,h.act_succ,coeff_tail,ih,ih]

variable [FiniteDimensional ℂ M]

def transpose (hk : ∀ k x, p (T.groupAction (i.groupHom k) x) = W.groupAction k (p x)) :
    T.Space →ₗ[ℂ] (h.coinduced W).Space :=
  (coeff D T p).codRestrict (space D W) fun x =>
    (T.isGKModule.1 x).map ((coeff D T p).intertwiningMap_of_isIntertwiningMap _ _
      (h.coeff_group hk))

theorem transpose_intertwines (hk : ∀ k x, p (T.groupAction (i.groupHom k) x) = W.groupAction k (p x))
    (hl : ∀ a x, p (T.lieAction (i.lieHom a) x) = W.lieAction a (p x)) :
    T.Intertwines (h.coinduced W) (h.transpose hk) :=
  ⟨fun k x => Subtype.ext (h.coeff_group hk k x),fun z x => Subtype.ext (h.coeff_lie hl z x)⟩

/-- Evaluation at the zeroth coordinate. -/
def counit (W : ModuleRep.{u,v,w} P) : (h.coinduced W).Space →ₗ[ℂ] W.Space :=
  (LinearMap.proj 0).comp (space D W).subtype

theorem apply_Y (x : (h.coinduced W).Space) :
    ((h.coinduced W).lieAction D.Y x).val = tail W x.val := h.act_Y W x.val

theorem eval_power (n : ℕ) (x : (h.coinduced W).Space) :
    h.counit W (((h.coinduced W).lieAction D.Y ^ n) x) = x.val n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ,Module.End.mul_apply,ih,apply_Y]; rfl

theorem intertwiner_apply {g : T.Space →ₗ[ℂ] (h.coinduced W).Space}
    (hg : T.Intertwines (h.coinduced W) g) (x : T.Space) (n : ℕ) :
    (g x).val n = h.counit W (g ((T.lieAction D.Y ^ n) x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have e : g (T.lieAction D.Y x) = (h.coinduced W).lieAction D.Y (g x) := hg.2 D.Y x
    rw [pow_succ,Module.End.mul_apply,← ih,e,apply_Y]
    rfl

theorem isRightAdjointValue (W : ModuleRep.{u,v,w} P) :
    IsRightAdjointValue i W (h.coinduced W) (h.counit W) := by
  refine ⟨h.geometric,?_,fun a x => h.act_zero W a x.val,?_⟩
  · intro k x
    rw [h.group_id]
    change D.χ k ^ 0 • W.groupAction k (x.val 0) = W.groupAction k (x.val 0)
    rw [pow_zero,one_smul]
  · intro T p hk hl
    refine ⟨h.transpose hk,⟨h.transpose_intertwines hk hl,rfl⟩,?_⟩
    rintro g ⟨hg,eg⟩
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    rw [h.intertwiner_apply hg]
    exact DFunLike.congr_fun eg _

/-- Apply a group intertwiner to each coordinate. -/
def mapSeq (D : WeightDenominator Q) {p : V.Space →ₗ[ℂ] W.Space}
    (hp : ∀ k x, p (V.groupAction k x) = W.groupAction k (p x)) :
    space D V →ₗ[ℂ] space D W := by
  let f : (ℕ → V.Space) →ₗ[ℂ] (ℕ → W.Space) := LinearMap.pi fun n => p.comp (LinearMap.proj n)
  have e (k : K) (x : ℕ → V.Space) : f (seqGroup D V k x) = seqGroup D W k (f x) := by
    funext n
    change p (D.χ k ^ n • V.groupAction k (x n)) = D.χ k ^ n • W.groupAction k (p (x n))
    rw [map_smul,hp]
  exact (f.comp (space D V).subtype).codRestrict (space D W) fun x =>
    (show IsFiniteVector (seqGroup D V) x.val from x.property).map
      (f.intertwiningMap_of_isIntertwiningMap (seqGroup D V) (seqGroup D W) e)

theorem mapSeq_intertwines {p : V.Space →ₗ[ℂ] W.Space} (hp : V.Intertwines W p) :
    (h.coinduced V).Intertwines (h.coinduced W) (mapSeq D (V := V) (W := W) hp.1) := by
  have hc := h.isRightAdjointValue V
  have hk : ∀ k x, (p.comp (h.counit V)) ((h.coinduced V).groupAction (i.groupHom k) x) =
      W.groupAction k ((p.comp (h.counit V)) x) :=
    fun k x => (congrArg p (hc.2.1 k x)).trans (hp.1 k _)
  have hl : ∀ a x, (p.comp (h.counit V)) ((h.coinduced V).lieAction (i.lieHom a) x) =
      W.lieAction a ((p.comp (h.counit V)) x) :=
    fun a x => (congrArg p (hc.2.2.1 a x)).trans (hp.2 a _)
  have e : mapSeq D (V := V) (W := W) hp.1 = h.transpose hk := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    exact congrArg p (h.eval_power n x).symm
  rw [e]
  exact h.transpose_intertwines hk hl

end Langlands.Archimedean.HarishChandraPair.Hyperplane
