import Langlands.Endoscopy.GenericIntertwining.ClassicalInducingModel
import Langlands.Endoscopy.GenericIntertwining.ClassicalGLParameter
import Langlands.Endoscopy.GenericIntertwining.ClassicalPacketOccurrence
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs
import Langlands.Endoscopy.Classical.TitsSplitBC
import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.Correspondence.BaseReciprocityCoherence

/-! # The tempered L-parameter of a representation of a standard Levi subgroup

For `Sp_{2n}` and `SO_{2n+1}` over a p-adic field `F` (`SplitBC.points b n F`), a standard
Levi subgroup `M = ∏_k GL_{n_k}(F) × G_-(F)` and a representation `π` of `M` with inducing
model `(τ_k)_k, σ`, the predicate `SplitBC.IsTemperedLeviParameter` says that the weight
spaces `X χ` of the standard representation of the dual group form a tempered L-parameter of
`π`: on the weights of the block `k` they are the L-parameter of `τ_k` under a local Langlands
correspondence for the general linear groups and its dual, and on the zero weight the
L-parameter of a tempered parameter `ψ` of `G_-` from a local packet system over the Weil
group of `F`, in whose packet `σ` occurs. The weight spaces `X` are those through which
`ArthurNormalization.BlockPairs` computes Arthur's normalizing factors.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.Cuts

/-- Every block of a set of cuts has positive width. -/
theorem width_pos {m : ℕ} (c : Cuts m) (k : c.ends) : 0 < c.width k := by
  have hk : 0 < k.val := (c.bounds k.val k.property).1
  have hs : c.start k < k.val := by
    unfold start
    exact (Finset.sup_lt_iff hk).mpr fun j hj => (Finset.mem_filter.mp hj).2
  exact Nat.sub_pos_of_lt hs

/-- The width of a block, as a positive natural number. -/
def widthPNat {m : ℕ} (c : Cuts m) (k : c.ends) : ℕ+ := ⟨c.width k, c.width_pos k⟩

end Langlands.Endoscopy.EvenOrthogonal.Cuts

namespace Langlands.Endoscopy.SplitBC

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.GenericIntertwining Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open Langlands.Endoscopy.ClassicalTits Langlands.Correspondence Langlands.Weil.Local
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints

universe u uP uA v w i g r o a y z t

/-- The index of the packet systems for the group `SplitBC.points b m`: `Sp_{2m}`
(`Index.sp m`, standard degree `2m + 1`) or `SO_{2m+1}` (`Index.oddSO m`, standard degree
`2m`). -/
def Family.index {Q : Type t} : Family → ℕ → Classification.Index Q
  | .sp, m => .sp m
  | .oddSO, m => .oddSO m

/-- Let `M = ∏_{k ∈ c.ends} GL_{width k}(F) × G_{n - c.last}(F)` be the standard Levi subgroup
of the cuts `c` of `G_n = SplitBC.points b n F`, and let `G_- = G_{n - c.last}` with index
`b.index (n - c.last)` in the local packet system `L` over the Weil group `W_F`. Through the
inducing model `(τ_k)_k, σ`, the weight spaces `X χ` (`χ` a restricted standard weight of the
Levi datum `BC.level b c`; parameters in matrix form over the model
`ClassicalReflection.Tower.base F` of `W_F`) are a tempered L-parameter of `π`, with residual
component `ψ`:
* `π` has the inducing model `(τ_k)_k, σ` (`IsInducingModel`);
* for each block `k` and each coordinate `i` of `k` (`c.start k ≤ i < k`), the weight space
  `X (e_i)` is a tempered L-parameter `φ` of dimension `width k`, the L-parameter of `τ_k`
  under `cGL` through `W_F ≃ Tower.base F` (`IsGLParameterOf`), and `X (-e_i)` is equivalent
  to the dual of `φ`;
* the zero weight space `X 0` has the standard degree of `G_-` and is, through `W_F`, the
  L-parameter of a tempered representative of the parameter `ψ`
  (`RepresentsTemperedParameter`);
* through the identification `e` of the group of the packet of `ψ` with `G_-(F)`, `σ`
  represents an occurrence in that packet (`RepresentsOccurrence`). -/
def IsTemperedLeviParameter {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family)
    {n : ℕ} (c : EvenOrthogonal.Cuts n) (cGL : FullMap.{u, uP, uA} F)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (ψ : (b.index (n - c.last) : Classification.Index (Quadratic (localWeilGroup F))).Param)
    (e : ((L.table (b.index (n - c.last)).extension).group
      ((b.index (n - c.last)).key ψ)).X ≃ₜ* points b (n - c.last) F.Carrier)
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic (b := b) F c).M V)
    {W : c.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (points b (n - c.last) F.Carrier) U) : Prop :=
  IsInducingModel F b c π τ σ ∧
  (∀ k : c.ends, ∀ i : Fin n, c.start k ≤ i.val → i.val < k.val →
    ∃ φ φ' : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (c.width k),
      X (restrict (BC.level b c) (axis i)) = ⟨c.width k, φ⟩ ∧
      X (restrict (BC.level b c) (-axis i)) = ⟨c.width k, φ'⟩ ∧
      TemperedL φ ∧ lClassOf φ' = lClassOf (dualL φ) ∧
      IsGLParameterOf F cGL (c.widthPNat k) (baseWeilEquiv F).toMulEquiv.toMonoidHom φ (τ k)) ∧
  (∃ φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
      (b.index (n - c.last) : Classification.Index (Quadratic (localWeilGroup F))).degree,
    X 0 = ⟨_, φ₀⟩ ∧
    ∃ φ : LRep .nonarchimedean (b.index (n - c.last) : Classification.Index (Quadratic (localWeilGroup F))).Weil
        (b.index (n - c.last) : Classification.Index (Quadratic (localWeilGroup F))).degree,
      RepresentsTemperedParameter (b.index (n - c.last)) ψ φ ∧
      ∀ (w : (b.index (n - c.last) : Classification.Index (Quadratic (localWeilGroup F))).Weil) (x : SL₂),
        φ.val (w, x) = φ₀.val (baseWeilEquiv F (CoTempered.ground _ w), x)) ∧
  RepresentsOccurrence (L.table (b.index (n - c.last)).extension)
    ((b.index (n - c.last)).key ψ) e σ

end Langlands.Endoscopy.SplitBC
