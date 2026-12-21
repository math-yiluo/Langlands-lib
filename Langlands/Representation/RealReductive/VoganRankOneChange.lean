import Langlands.Representation.RealReductive.VoganRankOneLaurent
import Langlands.Representation.RealReductive.VoganHyperplaneExact
import Langlands.Representation.RealReductive.VoganPolarizationShift

/-! # The residue morphism for opposite hyperplanes -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.Hyperplane
open VectorLocalization
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L M : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K M}
  {i : P.RelativePairHom Q} {D : WeightDenominator Q} {W : ModuleRep.{u,v,w} P}
  [FiniteDimensional ℂ M]

namespace RootString
variable {N : Type v} [LieRing N] [LieAlgebra ℂ N] {P' : HarishChandraPair K N}
  {j : P'.RelativePairHom Q} {V : ModuleRep.{u,v,w} P'} {F : WeightDenominator Q}

/-- Two coefficient systems related by the inverse weight of the lowering vector.
The second hyperplane acts through common weight directions, the raising vector
and a subspace acting trivially. -/
structure Change (r : RootString i D W) (j : P'.RelativePairHom Q)
    (F : WeightDenominator Q) (V : ModuleRep.{u,v,w} P') where
  eq : F.Y = i.lieHom r.x
  weight : ⁅i.lieHom r.x,i.lieHom r.H⁆ = (2 : ℂ) • i.lieHom r.x
  common : Submodule ℂ M
  stable : ∀ z ∈ common, ⁅D.Y,z⁆ ∈ common
  trivial : ∀ z ∈ common, ∃ a, i.lieHom a = z ∧ W.lieAction a = 0
  equiv : W.Space ≃ₗ[ℂ] V.Space
  group : ∀ k x, equiv (F.χ k • W.groupAction k x) = V.groupAction k (equiv x)
  lie : ∀ a, ∃ (b : L) (z : M) (t c d : ℂ), z ∈ common ∧
    j.lieHom a = i.lieHom b + t • D.Y + z ∧ ⁅i.lieHom r.x,i.lieHom b⁆ = c • i.lieHom r.x ∧
    ⁅D.Y,i.lieHom b⁆ = d • D.Y ∧ ∀ x, equiv (W.lieAction b x + c • x) = V.lieAction a (equiv x)

namespace Change
variable {r : RootString i D W} (C : Change r j F V) (h : Hyperplane i D) (g : Hyperplane j F)
local notation "A" => h.coinduced W
local notation "T" => r.lower h
local notation "B" => r.laurent h C.eq
local notation "G" => g.coinduced V

theorem coinduced_kill {z : M} (hz : z ∈ C.common) : (A).lieAction z = 0 := by
  have he (n : ℕ) (f : ℕ → W.Space) (a : M) (ha : a ∈ C.common) : h.act W a f n = 0 := by
    induction n generalizing f a with
    | zero =>
      obtain ⟨b,rfl,hb⟩ := C.trivial a ha
      rw [h.act_zero,hb,LinearMap.zero_apply]
    | succ n ih => rw [h.act_succ,ih _ a ha,ih _ _ (C.stable a ha),add_zero]
  exact LinearMap.ext fun x => Subtype.ext (funext fun n => he n x.val z hz)

theorem laurent_kill {z : M} (hz : z ∈ C.common) : (B).lieAction z = 0 := by
  suffices ∀ a, (A).lieAction a = 0 → (B).lieAction a = 0 from this z (C.coinduced_kill h hz)
  intro a
  induction a using ad_induction (i.lieHom r.x) (r.opposite C.eq).nilpotent with
  | zero => intro _; exact map_zero _
  | step a ih =>
    intro ha
    have hk := ih (by rw [LieHom.map_lie,ha,lie_zero])
    apply LinearMap.ext
    intro y
    obtain ⟨n,x,rfl⟩ := exists_frac (T) y
    rw [LinearMap.zero_apply]
    induction n with
    | zero => rw [r.lie_regular h C.eq,ha,LinearMap.zero_apply,map_zero]
    | succ n hn =>
      apply (op_bijective (T)).1
      rw [r.commute h C.eq,hk,LinearMap.zero_apply,op_frac,frac_succ,hn,zero_add,map_zero]

theorem invertible {Y : M} (hy : Y - F.Y ∈ C.common) : Function.Bijective ((B).lieAction Y) := by
  have hk := C.laurent_kill h hy
  rw [map_sub,sub_eq_zero] at hk
  rw [hk,r.laurent_F h C.eq]
  exact op_bijective _

/-- The residue with values in the other coefficient system. -/
def functional : (B).Space →ₗ[ℂ] V.Space := C.equiv.toLinearMap.comp (r.residue h)

variable [FiniteDimensional ℂ W.Space]

include g in
theorem functional_group (k : K) (z : (B).Space) :
    C.functional h ((B).groupAction (j.groupHom k) z) = V.groupAction k (C.functional h z) := by
  change C.equiv (r.residue h _) = _
  rw [g.group_id,r.residue_group h C.eq,C.group]
  rfl

omit [FiniteDimensional ℂ M] in
private theorem action_add (X : ModuleRep.{u,v,w} Q) (a y z : M) (t : ℂ) (x : X.Space)
    (hz : X.lieAction z = 0) : X.lieAction (a + t • y + z) x =
    X.lieAction a x + t • X.lieAction y x := by
  rw [map_add,hz,add_zero,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]

theorem functional_lie (a : N) (x : (B).Space) :
    C.functional h ((B).lieAction (j.lieHom a) x) = V.lieAction a (C.functional h x) := by
  obtain ⟨b,z,t,c,d,hz,e,hc,hd,he⟩ := C.lie a
  change C.equiv (r.residue h _) = _
  rw [e,action_add (B) _ _ _ _ _ (C.laurent_kill h hz),map_add,map_smul,
    r.residue_raise h C.eq C.weight,smul_zero,add_zero,r.residue_weight h C.eq b hc hd,he]
  rfl

/-- The map from Laurent fractions to coinduction from the opposite hyperplane. -/
def projection : (B).Space →ₗ[ℂ] (G).Space :=
  g.transpose («T» := B) (W := V) (p := C.functional h) (C.functional_group h g)

theorem projection_intertwines : (B).Intertwines (G) (C.projection h g) :=
  g.transpose_intertwines («T» := B) (W := V) (p := C.functional h)
    (C.functional_group h g) (C.functional_lie h)

theorem projection_apply (z : (B).Space) (n : ℕ) :
    (C.projection h g z).val n = C.equiv (r.residue h ((op (T) ^ n) z)) := by
  change C.equiv (r.residue h (((B).lieAction F.Y ^ n) z)) = _
  rw [r.laurent_F h C.eq]; rfl

theorem projection_kernel : LinearMap.range (frac (T) 0) = LinearMap.ker (C.projection h g) := by
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    apply Subtype.ext
    funext n
    rw [C.projection_apply,r.regular_vanish,map_zero]
    rfl
  · intro hz
    apply r.regular_of_vanish h z
    intro n
    apply C.equiv.injective
    rw [← C.projection_apply h g,hz,map_zero]
    rfl

theorem projection_surjective [FiniteDimensional ℂ V.Space] (hs : Separates V j F) :
    Function.Surjective (C.projection h g) := by
  intro f
  obtain ⟨N,hN⟩ := (g.finite_support V hs f).bddAbove
  have hf (n : ℕ) (hn : N+1 ≤ n) : C.equiv.symm (f.val n) = 0 := by
    have he : f.val n = 0 := by
      by_contra hne
      have hh : n ≤ N := hN hne
      omega
    rw [he,map_zero]
  obtain ⟨z,hz⟩ := r.exists_residues h _ (N+1) hf
  refine ⟨z,Subtype.ext ?_⟩
  funext n
  rw [C.projection_apply,hz,LinearEquiv.apply_symm_apply]

end Change
end RootString

open ModuleRep
variable [IsTopologicalGroup K] [CompactSpace K]
  {N : Type v} [LieRing N] [LieAlgebra ℂ N] {P' : HarishChandraPair K N}
  {j : P'.RelativePairHom Q} {F : WeightDenominator Q}
  {K' : Type u} [Group K'] [TopologicalSpace K']
  {M' : Type v} [LieRing M'] [LieAlgebra ℂ M'] {R : HarishChandraPair K' M'}
  {s : Q.RelativePairHom R}

/-- Passing from the hyperplane missing the lowering vector to the one missing
its opposite raises the degree by one. -/
theorem RootString.Change.derived {U : ModuleRep.{u,v,max u v w} P}
    {V : ModuleRep.{u,v,max u v w} P'} [FiniteDimensional ℂ U.Space] [FiniteDimensional ℂ V.Space]
    {r : RootString i D U} (C : RootString.Change r j F V) (h : Hyperplane i D) (g : Hyperplane j F)
    (hs : s.IsGeometric) (hv : Separates V j F) {Y : WeightDenominator Q}
    (hy : Y.Y - F.Y ∈ C.common) (hn : Y.NilOnTests.{u,v,u,v,max u v w} s)
    {n : ℕ} {H : ModuleRep.{u,v,max u v w} R} (hV : IsDerivedRightAdjointValue (s.comp j) n V H) :
    IsDerivedRightAdjointValue (s.comp i) (n+1) U H := by
  apply (h.derived_iff hs U (n+1) H).mpr
  exact hn.shift (r.laurent_regular h C.eq) (frac_injective _ (r.lower_injective h) 0)
    (C.projection_intertwines h g) (C.projection_surjective h g hv) (C.projection_kernel h g)
    (C.invertible h hy) ((g.derived_iff hs V n H).mp hV)

end Langlands.Archimedean.HarishChandraPair.Hyperplane
