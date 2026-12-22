import Langlands.Endoscopy.GenericIntertwining.ClassicalLeviParameter
import Langlands.Endoscopy.Classical.TitsUnitary
import Langlands.Endoscopy.Parameter.ConjugateTensorOrder
import Langlands.LocalFactor.CommonClosureIntermediateWeil
import Langlands.Weil.Local.ExtensionWeilEquiv

/-! # The tempered L-parameter of a representation of a standard Levi subgroup of a unitary group

For a quadratic extension `E/F` of p-adic fields, the quasi-split unitary group
`QuasiSplitUnitary.points F E b n` in `N = SplitBC.size b n` variables has, for the cuts `c`, the
standard Levi subgroup `M = ∏_k GL_{width k}(E) × U_{N_-}`, `N_- = SplitBC.size b (n - c.last)`.
Its L-parameters are read on the Weil group `W_{E'} = weilSubgroup F E'` of the intermediate
field `E'` of the specified algebraic closure of `F` that is identified with `E` by a
`ℚ_p`-algebra isomorphism `κ : E' ≃ E` over `F`. For a representation `π` of `M` with inducing
model `(τ_k)_k, σ`, the predicate `QuasiSplitUnitary.IsTemperedLeviParameter` says that the weight
spaces `X χ` of the standard representation of the dual group `GL_N(ℂ)`, restricted to `W_{E'}`,
form a tempered L-parameter of `π`. On the weights of the block `k` they are the L-parameter of
`τ_k` under a local Langlands correspondence for the general linear groups over `E`, read
through `κ`, and its conjugate dual. On the zero weight they are the L-parameter of a tempered
parameter `ψ` of `U_{N_-}` from a local packet system over the Weil group of `F`, in whose packet
`σ` occurs. The weight spaces `X` are those through which
`ArthurNormalization.UnitaryBlockPairs` computes Arthur's normalizing factors.
-/

noncomputable section

namespace Langlands.Endoscopy.QuasiSplitUnitary

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.GenericIntertwining Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open Langlands.Endoscopy.ClassicalTits Langlands.Correspondence Langlands.Weil.Local
open Langlands.LocalFactor.CommonClosure
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u u' uP uA v w i g r o a y z

/-- The index of the packet systems for the unitary group `U_m` of the quadratic extension cut
out by the quadratic character `q` of `W` (`Index.unitary q m`, standard degree `m`). -/
abbrev unitaryIndex {W : Type u} [Group W] [TopologicalSpace W] (q : Quadratic W) (m : ℕ) :
    Classification.Index (Quadratic W) :=
  .unitary q m

/-- The `ℚ_p`-algebra structure of the intermediate field `E'` as the p-adic field
`E'.asPadicField`: through `F`. -/
local instance intermediateAlgebra {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (E' : Extension F) : Algebra (Padic p) E'.field :=
  (E'.asPadicField (p := p)).algebra

/-- The isomorphism `W_E ≃ W_{E'}` read through `κ : E' ≃ E`: the local Weil map of `κ`
(`extensionWeilEquiv`) followed by the identification of the Weil group of the intermediate field
`E'` with its fixing subgroup `W_{E'}` of `W_F` (`standaloneWeilEquiv`). -/
abbrev intermediateWeilOf {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{u'} p)
    (E' : Extension F) (κ : E'.field ≃ₐ[Padic p] E.Carrier) :
    localWeilGroup E ≃ₜ* weilSubgroup F E' :=
  (extensionWeilEquiv (E'.asPadicField (p := p)) E κ).trans (standaloneWeilEquiv F E')

/-- Let `M = ∏_{k ∈ c.ends} GL_{width k}(E) × U_{N_-}` be the standard Levi subgroup of the cuts
`c` of `U_N = QuasiSplitUnitary.points F E b n`, where `N = SplitBC.size b n` and
`N_- = SplitBC.size b (n - c.last)`. Let `E'` be an intermediate field of the specified algebraic
closure of `F` and `κ : E' ≃ E` a `ℚ_p`-algebra isomorphism. Let `q` be a quadratic character
of `W_F`, `U_{N_-}` the group of index `Index.unitary q N_-` in the local packet system `L` over
`W_F`, and `ψ` a parameter of it. Through the inducing model `(τ_k)_k, σ`, the weight spaces
`X χ` (`χ` a restricted standard weight of the Levi datum `Unitary.level b c`; parameters of the
Weil group `W_{E'} = weilSubgroup F E'` in matrix form) are a tempered L-parameter of `π`, with
residual component `ψ`:
* `κ` is the identity on `F`, and `q` cuts out `E'`: its kernel is `W_{E'}`;
* `π` has the inducing model `(τ_k)_k, σ` (`IsInducingModel`);
* for each block `k` and each coordinate `i` of `k` (`c.start k ≤ i < k`), the weight space
  `X (e_i)` is a tempered L-parameter `φ` of `W_{E'}` of dimension `width k`, the L-parameter of
  `τ_k` under `cGL` (a correspondence for the general linear groups over `E`) through
  `W_E ≃ W_{E'}` (`intermediateWeilOf`, `IsGLParameterOf`), and `X (-e_i)` is equivalent to the
  dual of the conjugate `x ↦ φ (w⁻¹ x w)` of `φ` by every `w` of `W_F` outside `W_{E'}`
  (`QuadraticWeilLift.conjugateL`);
* the zero weight space `X 0` has dimension `N_-` and, as a representation of
  `ker q = W_{E'}`, is the L-parameter of a tempered representative of the parameter `ψ`
  (`RepresentsTemperedParameter`);
* through the identification `e` of the group of the packet of `ψ` with `U_{N_-}`, `σ`
  represents an occurrence in that packet (`RepresentsOccurrence`). -/
def IsTemperedLeviParameter {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (E : PadicField.{u'} p) [Algebra F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (E' : Extension F) (κ : E'.field ≃ₐ[Padic p] E.Carrier)
    (b : SplitBC.Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)
    (cGL : FullMap.{u', uP, uA} E)
    (q : Quadratic (localWeilGroup F))
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (ψ : (unitaryIndex q (SplitBC.size b (n - c.last))).Param)
    (e : ((L.table (unitaryIndex q (SplitBC.size b (n - c.last))).extension).group
      ((unitaryIndex q (SplitBC.size b (n - c.last))).key ψ)).X ≃ₜ*
        points F E b (n - c.last))
    (X : Weight (SplitBC.size b n) → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F E') d)
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic F E b c).M V)
    {W : c.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) E.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (points F E b (n - c.last)) U) : Prop :=
  (∀ x : F.Carrier, κ (algebraMap F.Carrier E'.field x) = algebraMap F.Carrier E.Carrier x) ∧
  q.val.ker = weilSubgroup F E' ∧
  IsInducingModel F E b c π τ σ ∧
  (∀ k : c.ends, ∀ i : Fin (SplitBC.size b n), c.start k ≤ i.val → i.val < k.val →
    ∃ φ φ' : LRep .nonarchimedean (weilSubgroup F E') (c.width k),
      X (restrict (Unitary.level b c) (axis i)) = ⟨c.width k, φ⟩ ∧
      X (restrict (Unitary.level b c) (-axis i)) = ⟨c.width k, φ'⟩ ∧
      TemperedL φ ∧
      (∀ s : QuadraticWeilLift F E', lClassOf φ' = lClassOf (dualL (s.conjugateL φ))) ∧
      IsGLParameterOf E cGL (c.widthPNat k)
        (intermediateWeilOf F E E' κ).toMulEquiv.toMonoidHom φ (τ k)) ∧
  (∃ φ₀ : LRep .nonarchimedean (weilSubgroup F E')
      (unitaryIndex q (SplitBC.size b (n - c.last))).degree,
    X 0 = ⟨_, φ₀⟩ ∧
    ∃ φ : LRep .nonarchimedean (unitaryIndex q (SplitBC.size b (n - c.last))).Weil
        (unitaryIndex q (SplitBC.size b (n - c.last))).degree,
      RepresentsTemperedParameter (unitaryIndex q (SplitBC.size b (n - c.last))) ψ φ ∧
      ∀ (w : (unitaryIndex q (SplitBC.size b (n - c.last))).Weil)
        (hw : CoTempered.ground _ w ∈ weilSubgroup F E') (x : SL₂),
        φ.val (w, x) = φ₀.val (⟨CoTempered.ground _ w, hw⟩, x)) ∧
  RepresentsOccurrence (L.table (unitaryIndex q (SplitBC.size b (n - c.last))).extension)
    ((unitaryIndex q (SplitBC.size b (n - c.last))).key ψ) e σ

end Langlands.Endoscopy.QuasiSplitUnitary
