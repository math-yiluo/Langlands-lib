import Langlands.Geometry.FormalGroup.DieudonneCovectorAffineEvaluation
import Langlands.Algebra.FiniteGroupLikeComplement
import Langlands.Geometry.FormalGroup.DieudonneCovectorGraph
import Langlands.Geometry.FormalGroup.DieudonneCovectorGroupLike

/-! # Affine reconstruction over an algebraically closed field -/

noncomputable section

namespace Langlands.DieudonneCovectors

open WittCovector WithConv GroupScheme.Cartier.FiniteDual FiniteFrobenius

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]
  [CharP A p]

local notation "P" => groupLikeProjection p k A
local notation "Q" => FiniteFrobenius.complement k A p
local notation "M" => primitives p k A
local notation "V" => verschiebung p k A

private local instance dualChar : CharP (Dual k A) p := bialgebraCharP p k _

private theorem pow_zero_of_iterate (n : ℕ) (x : M) (hx : (V^[n]) x = 0) (ξ : Dual k A) :
    (ξ ^ (p ^ n)) (x.val.coeff 0) = 0 := by
  induction n generalizing x with
  | zero =>
    change x = 0 at hx
    rw [hx]
    exact map_zero (ξ ^ (p ^ 0)).ofConv
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hx
    have he := ih _ hx
    change (ξ ^ (p ^ n)) (x.val.coeff (0+1)) = 0 at he
    rw [verschiebung_coeff_eq_coordinateVerschiebung, coordinateVerschiebung_pairing,
      ← pow_mul, ← pow_succ] at he
    exact (frobeniusEquiv k p).symm.injective (he.trans (map_zero _).symm)

/-- The group-like projection annihilates every primitive killed by an iterate of V. -/
theorem map_groupLikeProjection_eq_zero (x : M) (hx : ∃ n : ℕ, (V^[n]) x = 0) :
    map p k P x = 0 := by
  obtain ⟨n,hn⟩ := hx
  apply coeff_zero_injective p k
  change (Full.map (P).toAlgHom x.val).coeff 0 = 0
  rw [Full.map_coeff]
  apply (Module.evalEquiv k A).injective
  apply LinearMap.ext
  intro ξ
  change toConv ξ (P (x.val.coeff 0)) = ξ 0
  obtain ⟨η,hη⟩ := projection_roots p k (Dual k A) (toConv ξ) n
  rw [groupLikeProjection_pair, ← hη, pow_zero_of_iterate p k n x hn, map_zero]

theorem map_complement_add (x : M) : map p k Q x + map p k P x = x := by
  apply Subtype.ext
  have h := map_conv_mul p k (toConv (Q).toAlgHom) (toConv (P).toAlgHom) x
  rw [complement_mul, ofConv_toConv, Full.map_id, LinearMap.id_apply] at h
  exact h.symm

variable {B : Type u} [CommRing B] [Algebra k B] [CharP B p]
  (g : primitives p k A →ₗ[WittVector p k] Full p B)

/-- Evaluation after the group-like projection is determined by the V-fixed elements. -/
theorem groupLikeProjection_evaluation [IsAlgClosed k] (hfin : IsFiniteLength (WittVector p k) M)
    (b : A →ₐ[k] B) (hb : ∀ x : M, V x = x → Full.map b x.val = g x) (x : M) :
    Full.map b (map p k P x).val = g (map p k P x) := by
  let f := (Full.map (p := p) b).comp (M).subtype
  have hs := WittSemilinear.span_nil_fixed V hfin
  suffices f.comp (map p k P) = g.comp (map p k P) from DFunLike.congr_fun this x
  apply LinearMap.ext
  intro y
  apply LinearMap.eqOn_span _ (show y ∈ Submodule.span (WittVector p k)
    {z : M | (∃ n : ℕ, (V^[n]) z = 0) ∨ V z = z} by rw [hs]; trivial)
  rintro z (hz|hz)
  · change f (map p k P z) = g (map p k P z)
    rw [map_groupLikeProjection_eq_zero p k z hz, map_zero, map_zero]
  · exact hb _ (by rw [← map_verschiebung, hz])

attribute [local instance] imageHopf

local notation "U" => AlgHom.range (BialgHom.toAlgHom Q)
local notation "j" => imageInclusion Q
local notation "r" => imageMap Q

private local instance imageChar : CharP (FiniteFrobenius.complement k A p).toAlgHom.range p :=
  bialgebraCharP p k _

private local instance imageCocomm : Coalgebra.IsCocomm k
    (FiniteFrobenius.complement k A p).toAlgHom.range :=
  subbialgebra_isCocomm U (comul_image Q)

/-- Restricting the prescribed action to the complementary Hopf subalgebra. -/
def complementEvaluation : primitives p k U →ₗ[WittVector p k] Full p B :=
  g.comp (map p k j)

variable (hf : ∀ x : primitives p k A, g (frobenius p k A x) = Full.frobenius (k := k) (g x))
  (hv : ∀ x : primitives p k A, g (verschiebung p k A x) = Full.verschiebung (k := k) (g x))

include hf hv in
theorem existsUnique_complement [IsAlgClosed k] :
    ∃! c : U →ₐ[k] B, ∀ x : primitives p k U, Full.map c x.val = complementEvaluation p k g x := by
  apply existsUnique_of_dual_nil p k _ _ _ (complement_dual_nil k A p)
  · intro x
    rw [complementEvaluation, LinearMap.comp_apply, map_frobenius, hf]
    rfl
  · intro x
    rw [complementEvaluation, LinearMap.comp_apply, map_verschiebung, hv]
    rfl

omit [CharP A p] [CharP B p] in
private theorem point_decomposition (f : A →ₐ[k] B) :
    toConv (f.comp (Q).toAlgHom) * toConv (f.comp (P).toAlgHom) = toConv f := by
  apply ofConv_injective
  rw [← AlgHom.comp_convMul_distrib, complement_mul]
  rfl

include hf hv in
/-- Affine reconstruction from a finite length module of primitive covectors over
an algebraically closed field, assuming the group-like elements are unipotent. -/
theorem existsUnique_of_isAlgClosed [IsAlgClosed k] (a : ℤ_[p] →+* k)
    (hn : ∀ u : GroupLike k A, IsNilpotent (u.val - 1))
    (hfin : IsFiniteLength (WittVector p k) M) :
    ∃! f : A →ₐ[k] B, ∀ x : M, Full.map f x.val = g x := by
  obtain ⟨b,hb⟩ := exists_extension p k A (groupLikeCharacter a hn g hv)
  obtain ⟨c,hc,hu⟩ := existsUnique_complement p k g hf hv
  let d := toConv (c.comp (r).toAlgHom) * toConv (b.comp (P).toAlgHom)
  have hd (x : M) : Full.map d.ofConv x.val = g x := by
    have hb' := groupLikeProjection_evaluation p k g hfin b
      ((groupLikeCharacter_iff a hn g hv b).mp hb) x
    refine (congrArg Multiplicative.toAdd (map_mul (evaluate x) (toConv (c.comp (r).toAlgHom))
      (toConv (b.comp (P).toAlgHom)))).trans ?_
    change Full.map (c.comp (r).toAlgHom) x.val + Full.map (b.comp (P).toAlgHom) x.val = _
    rw [Full.map_comp, Full.map_comp,
        LinearMap.comp_apply, LinearMap.comp_apply]
    change Full.map c (map p k r x).val + Full.map b (map p k P x).val = _
    rw [hc, hb']
    change g (map p k Q x) + g (map p k P x) = g x
    rw [← map_add, map_complement_add]
  refine ⟨d.ofConv,hd, fun f h => ?_⟩
  have he : f.comp (j).toAlgHom = c := by
    apply hu
    intro x
    rw [Full.map_comp, LinearMap.comp_apply]
    exact h (map p k j x)
  have hq : f.comp (Q).toAlgHom = c.comp (r).toAlgHom := by rw [← he]; rfl
  have hp : f.comp (P).toAlgHom = b.comp (P).toAlgHom := by
    have ht := (groupLikeCharacter_iff a hn g hv f).mpr (fun x _ => h x)
    exact AlgHom.ext (groupLikeProjection_ext p k A f b fun u => (ht u).trans (hb u).symm)
  have ht := point_decomposition p k f
  rw [hq,hp] at ht
  exact congrArg ofConv ht.symm

end Langlands.DieudonneCovectors
