import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalLeviParameter
import Langlands.Endoscopy.Classical.EvenFullLevi
import Langlands.Endoscopy.Parameter.BlockSum

/-! # The tempered L-parameter of a representation of a standard Levi subgroup of `O_{2m+2}`

For the full orthogonal group `O_{2m+2}` of the quadratic form of discriminant `d` over a p-adic
field `F` (`ClassicalTits.Even.fullPoints m d`) and a standard flag `s`, the standard Levi
subgroup `fullM s` is `∏_k GL_{n_k}(F) × O_{2(m - c.last) + 2}(F)` when `s` has no wing, and
`∏_k GL_{n_k}(F)` when `s` has a wing before the last coordinate. This file defines the inducing
models of representations of these Levi subgroups and the predicates saying that the weight
spaces `X χ` of the standard representation of the dual group form a tempered L-parameter of
such a representation. On the weights of the block `k` they are the L-parameter of `τ_k` under
a local Langlands correspondence for the general linear groups and its dual. The parameter of
the residual factor `O_{2(m - c.last) + 2}` is a tempered parameter `ψ` of the even orthogonal
index, and `σ` is a member of the packet of `ψ` on the full orthogonal group. The parameter of
`ψ` is carried by the zero weight, except for a split residual `O_2`, whose parameter
`χ ⊕ χ⁻¹` is carried by the weights `± e_m`.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.GenericIntertwining Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open Langlands.Endoscopy.ClassicalTits Langlands.Correspondence Langlands.Weil.Local
open Langlands.Endoscopy.ClassicalTits.Even (fullPoints fullM)
open scoped Langlands.PadicField.CanonicalLocalField

universe u uP uA v w i g r o a y z t q

/-- `e` is the block Levi product map of the flag `s` in `O_{2m+2}`: the entry
`(coord i, coord j)` of `e (a, h)` is that of `s.cuts.blockAction a h`, where the smaller full
orthogonal group `O_{2(m - c.last) + 2}` enters through `ClassicalTits.Even.FullLevi.chart`. -/
def IsFullBlockLeviProduct {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (s : StandardFlag m d)
    (e : (s.cuts.Blocks F.Carrier × fullPoints (m - s.cuts.last) d) →* fullM s) : Prop :=
  ∀ (a : s.cuts.Blocks F.Carrier) (h : full (m - s.cuts.last) d) (i j : Index m),
    (e (a, Even.FullLevi.chart F (m - s.cuts.last) d h)).val.val.val (coord m i)
        (coord m j) =
      s.cuts.blockAction a h (Pi.single j 1) i

/-- `e` is the wing Levi product map of the flag `⟨c, some r⟩` in `O_{2m+2}`: the entry
`(coord i, coord j)` of `e a` is that of `c.wingAction r a`. -/
def IsFullWingLeviProduct {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val})
    (e : c.finish.Blocks F.Carrier →* fullM (⟨c, some r⟩ : StandardFlag m d)) : Prop :=
  ∀ (a : c.finish.Blocks F.Carrier) (i j : Index m),
    (e a).val.val.val (coord m i) (coord m j) = c.wingAction r a (Pi.single j 1) i

/-- The representation `π` of the standard Levi subgroup
`fullM s = ∏_{k ∈ c.ends} GL_{width k}(F) × O_{2(m - c.last) + 2}(F)` of the flag `s` of
`O_{2m+2}` has the inducing model `(τ_k)_k, σ`: through a block Levi product map `e`, `π` is
isomorphic to `(⊠_k τ_k) ⊠ σ`. -/
def IsFullBlockInducingModel {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (s : StandardFlag m d) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (fullM s) V)
    {W : s.cuts.ends → Type w} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : s.cuts.ends, Representation ℂ (GL (Fin (s.cuts.width k)) F.Carrier) (W k))
    {U : Type w} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (fullPoints (m - s.cuts.last) d) U) : Prop :=
  ∃ e, IsFullBlockLeviProduct F s e ∧ IsBlockTensorModel e π τ σ

/-- The representation `π` of the Levi subgroup `fullM ⟨c, some r⟩ = ∏_{k ∈ c.finish.ends}
GL_{width k}(F)` of the flag `⟨c, some r⟩` of `O_{2m+2}` has the inducing model `(τ_k)_k`:
through a wing Levi product map `e`, `π` is isomorphic to `⊠_k τ_k`. -/
def IsFullWingInducingModel {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val})
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (fullM (⟨c, some r⟩ : StandardFlag m d)) V)
    {W : c.finish.ends → Type w} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.finish.ends, Representation ℂ (GL (Fin (c.finish.width k)) F.Carrier) (W k)) :
    Prop :=
  ∃ e, IsFullWingLeviProduct F c r e ∧
    Nonempty (Representation.Equiv (π.comp e) (Langlands.FiniteTensor.external τ))

/-- Let `s` be a standard flag without wing of the full orthogonal group `O_{2m+2}` of
discriminant `d` (`fullPoints m d`) with cuts `c = s.cuts`, and let
`fullM s = ∏_{k ∈ c.ends} GL_{width k}(F) × O_{2(m - c.last) + 2}(F)` be its standard Levi
subgroup. Let `η` be the discriminant character of `d` and `G_- = evenIndex (m - c.last) η` the
index of `SO_{2(m - c.last) + 2}` in the local packet system `L` over `W_F`, whose packets are
packets of the full orthogonal group. Through the block inducing model `(τ_k)_k, σ`, the weight
spaces `X χ` (`χ` a restricted standard weight of the Levi datum `Even.fullLevel s ρ`, for a
field `K ⊇ F` and `ρ ∈ K`; parameters in matrix form over the model
`ClassicalReflection.Tower.base F` of `W_F`) are a tempered L-parameter of `π`, with residual
component `ψ`:
* `s` has no wing;
* `π` has the block inducing model `(τ_k)_k, σ` (`IsFullBlockInducingModel`);
* `η` is the discriminant character of `d` (`IsDiscriminantCharacter`);
* for each block `k` and each coordinate `i` of `k` (`c.start k ≤ i < k`), the weight space
  `X (e_i)` is a tempered L-parameter `φ` of dimension `width k`, the L-parameter of `τ_k`
  under `cGL` through `W_F ≃ Tower.base F` (`IsGLParameterOf`), and `X (-e_i)` is equivalent
  to the dual of `φ`;
* there is an L-parameter `φ₀` over `Tower.base F` of the standard degree
  `2(m - c.last) + 2` of `G_-` that is, through `W_F`, the L-parameter of a tempered
  representative of `ψ` (`RepresentsTemperedParameter`); unless `c.last = m` and `d` is a
  square, `φ₀` is the zero weight space `X 0`;
* if `c.last = m` and `d` is a square (the residual group is the split `O_2`, and `e_m` lies in
  the split centre), the zero weight space `X 0` is zero-dimensional, the weight spaces
  `X (e_m)` and `X (-e_m)` are characters `χ` and `χ'` with `χ'` equivalent to the dual of
  `χ`, and `φ₀` is equivalent to `χ ⊕ χ'` (`IsBlockSum`);
* through the identification `e` of the group of the packet of `ψ` with
  `O_{2(m - c.last) + 2}(F)`, `σ` is isomorphic to a member of that packet
  (`RepresentsOccurrence`). -/
def IsTemperedFullBlockLeviParameter {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (s : StandardFlag m d) {K : Type q} [Field K] [CharZero K]
    [Algebra F.Carrier K] (ρ : K) (cGL : FullMap.{u, uP, uA} F)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (η : Option (Quadratic (localWeilGroup F)))
    (ψ : (evenIndex (m - s.cuts.last) η :
      Classification.Index (Quadratic (localWeilGroup F))).Param)
    (e : ((L.table (evenIndex (m - s.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).extension).group
      ((evenIndex (m - s.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).key ψ)).X ≃ₜ*
      fullPoints (m - s.cuts.last) d)
    (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (fullM s) V)
    {W : s.cuts.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : s.cuts.ends, Representation ℂ (GL (Fin (s.cuts.width k)) F.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (fullPoints (m - s.cuts.last) d) U) : Prop :=
  s.wing = none ∧
  IsFullBlockInducingModel F s π τ σ ∧ IsDiscriminantCharacter F d η ∧
  (∀ k : s.cuts.ends, ∀ i : Fin (m + 1), s.cuts.start k ≤ i.val → i.val < k.val →
    ∃ φ φ' : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (s.cuts.width k),
      X (restrict (Even.fullLevel s ρ) (axis i)) = ⟨s.cuts.width k, φ⟩ ∧
      X (restrict (Even.fullLevel s ρ) (-axis i)) = ⟨s.cuts.width k, φ'⟩ ∧
      TemperedL φ ∧ lClassOf φ' = lClassOf (dualL φ) ∧
      IsGLParameterOf F cGL (s.cuts.widthPNat k) (baseWeilEquiv F).toMulEquiv.toMonoidHom φ
        (τ k)) ∧
  (∃ φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
      (evenIndex (m - s.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).degree,
    (¬ (s.cuts.last = m ∧ IsSquare (d : F.Carrier)) → X 0 = ⟨_, φ₀⟩) ∧
    (s.cuts.last = m → IsSquare (d : F.Carrier) →
      (X 0).1 = 0 ∧
      ∃ χ χ' : LRep .nonarchimedean (ClassicalReflection.Tower.base F) 1,
        X (restrict (Even.fullLevel s ρ) (axis (Fin.last m))) = ⟨1, χ⟩ ∧
        X (restrict (Even.fullLevel s ρ) (-axis (Fin.last m))) = ⟨1, χ'⟩ ∧
        lClassOf χ' = lClassOf (dualL χ) ∧ IsBlockSum φ₀ χ χ') ∧
    ∃ φ : LRep .nonarchimedean (evenIndex (m - s.cuts.last) η :
          Classification.Index (Quadratic (localWeilGroup F))).Weil
        (evenIndex (m - s.cuts.last) η :
          Classification.Index (Quadratic (localWeilGroup F))).degree,
      RepresentsTemperedParameter (evenIndex (m - s.cuts.last) η) ψ φ ∧
      ∀ (w : (evenIndex (m - s.cuts.last) η :
          Classification.Index (Quadratic (localWeilGroup F))).Weil) (x : SL₂),
        φ.val (w, x) = φ₀.val (baseWeilEquiv F (CoTempered.ground _ w), x)) ∧
  RepresentsOccurrence (L.table (evenIndex (m - s.cuts.last) η :
      Classification.Index (Quadratic (localWeilGroup F))).extension)
    ((evenIndex (m - s.cuts.last) η :
      Classification.Index (Quadratic (localWeilGroup F))).key ψ) e σ

/-- Let `r` be a square root of `d` in `F` and `⟨c, some r⟩` a standard flag of the split
`O_{2m+2}` (`fullPoints m d`) with cuts `c` and wing `r` before the last coordinate
(`c.last < m`), whose standard Levi subgroup is `fullM ⟨c, some r⟩ = ∏_{k ∈ c.finish.ends}
GL_{width k}(F)` (the last block, of the coordinates `c.last ≤ i ≤ m`, embedded through the wing
`r`). Through the wing inducing model `(τ_k)_k`, the weight spaces `X χ` (`χ` a restricted
standard weight of the Levi datum `Even.fullLevel ⟨c, some r⟩ ρ`, for a field `K ⊇ F` and
`ρ ∈ K`; parameters in matrix form over `ClassicalReflection.Tower.base F`) are a tempered
L-parameter of `π`:
* `c.last < m`;
* `π` has the wing inducing model `(τ_k)_k` (`IsFullWingInducingModel`);
* for each block `k` of `c.finish` and each coordinate `i` of `k`, with signed coordinate
  `ε_i = wingAxis ⟨c, some r⟩ ρ i` (`-e_m` for `i = m` when the wing is `-ρ`, and `e_i`
  otherwise), the weight space `X ε_i` is a tempered L-parameter `φ` of dimension `width k`,
  the L-parameter of `τ_k` under `cGL` through `W_F ≃ Tower.base F` (`IsGLParameterOf`), and
  `X (-ε_i)` is equivalent to the dual of `φ`;
* the zero weight space `X 0` is zero-dimensional. -/
def IsTemperedFullWingLeviParameter {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val}) {K : Type q} [Field K]
    [CharZero K] [Algebra F.Carrier K] (ρ : K) (cGL : FullMap.{u, uP, uA} F)
    (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (fullM (⟨c, some r⟩ : StandardFlag m d)) V)
    {W : c.finish.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.finish.ends, Representation ℂ (GL (Fin (c.finish.width k)) F.Carrier) (W k)) :
    Prop :=
  c.last < m ∧ IsFullWingInducingModel F c r π τ ∧
  (∀ k : c.finish.ends, ∀ i : Fin (m + 1), c.finish.start k ≤ i.val → i.val < k.val →
    ∃ φ φ' : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (c.finish.width k),
      X (restrict (Even.fullLevel (⟨c, some r⟩ : StandardFlag m d) ρ)
        (wingAxis (⟨c, some r⟩ : StandardFlag m d) ρ i)) = ⟨c.finish.width k, φ⟩ ∧
      X (restrict (Even.fullLevel (⟨c, some r⟩ : StandardFlag m d) ρ)
        (-wingAxis (⟨c, some r⟩ : StandardFlag m d) ρ i)) = ⟨c.finish.width k, φ'⟩ ∧
      TemperedL φ ∧ lClassOf φ' = lClassOf (dualL φ) ∧
      IsGLParameterOf F cGL (c.finish.widthPNat k) (baseWeilEquiv F).toMulEquiv.toMonoidHom φ
        (τ k)) ∧
  (X 0).1 = 0

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
