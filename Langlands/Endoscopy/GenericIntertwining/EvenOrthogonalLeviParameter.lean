import Langlands.Endoscopy.GenericIntertwining.ClassicalLeviParameter
import Langlands.Endoscopy.Classical.TitsEven

/-! # The tempered L-parameter of a representation of a standard Levi subgroup of `SO_{2m+2}`

For the quasi-split group `SO_{2m+2}` of discriminant `d` over a p-adic field `F`
(`EvenOrthogonal.MatrixModel.points m d`), a standard flag `s` without wing, with Levi subgroup
`M = ∏_k GL_{n_k}(F) × SO_{2(m - c.last) + 2}(F)`, and a representation `π` of `M` with block
inducing model `(τ_k)_k, σ`, the predicate `IsTemperedBlockLeviParameter` says that the weight
spaces `X χ` of the standard representation of the dual group form a tempered L-parameter of
`π`: on the weights of the block `k` they are the L-parameter of `τ_k` under a local Langlands
correspondence for the general linear groups and its dual, and on the zero weight the
L-parameter of a tempered parameter `ψ` of the even orthogonal index of `SO_{2(m - c.last) + 2}`
and of the discriminant character `η` of `d`, in a local packet system over the Weil group of
`F`. The packets of that index live on the full orthogonal group, and `σ` occurs in the
restriction to `SO` of a member of the packet of `ψ`.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.GenericIntertwining Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open Langlands.Endoscopy.ClassicalTits Langlands.Correspondence Langlands.Weil.Local
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u uP uA v w i g r o a y z t q

/-- The quadratic character `η` of the Weil group `W_F`, or its absence, is the discriminant
character of `d ∈ Fˣ`: for a square root `z` of `d` in the algebraic closure of `F`, an element
`w ∈ W_F` has `η(w) = 1` (read as `1` when `η` is absent) exactly when its image in the
absolute Galois group fixes `z`. Then `η` is absent exactly when `d` is a square, and otherwise
`η` is the character of the quadratic extension `F(√d)`. -/
def IsDiscriminantCharacter {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (d : F.Carrierˣ)
    (η : Option (Quadratic (localWeilGroup F))) : Prop :=
  ∃ z : AlgebraicClosure F.Carrier,
    z ^ 2 = algebraMap F.Carrier (AlgebraicClosure F.Carrier) d.val ∧
    ∀ w : localWeilGroup F, (η.elim (1 : localWeilGroup F →* ℂˣ) Subtype.val) w = 1 ↔
      (show AlgebraicClosure F.Carrier ≃ₐ[F.Carrier] AlgebraicClosure F.Carrier from
        localProjection F w) z = z

/-- The even orthogonal index `Index.evenO (k + 1) η` of the packet systems for
`SO_{2k+2}` with discriminant character `η`, of standard degree `2k + 2`. -/
def evenIndex {Q : Type t} (k : ℕ) (η : Option Q) : Classification.Index Q :=
  .evenO (k + 1) η (fun h => absurd h (Nat.succ_ne_zero k))

/-- Let `s` be a standard flag of the quasi-split `SO_{2m+2}` of discriminant `d`
(`points m d`) with cuts `c = s.cuts`, and let
`M = ∏_{k ∈ c.ends} GL_{width k}(F) × SO_{2(m - c.last) + 2}(F)` be its standard Levi subgroup.
Let `η` be the discriminant character of `d` and `G_- = evenIndex (m - c.last) η` the index of
`SO_{2(m - c.last) + 2}` in the local packet system `L` over `W_F`, whose packets are packets of
the full orthogonal group. Through the block inducing model `(τ_k)_k, σ`, the weight spaces `X χ`
(`χ` a restricted standard weight of the Levi datum `Even.level s ρ`, for a field `K ⊇ F` and
`ρ ∈ K`; parameters in matrix form over the model `ClassicalReflection.Tower.base F` of `W_F`)
are a tempered L-parameter of `π`, with residual component `ψ`:
* `s` has no wing; if `c.last = m` then `d` is not a square (otherwise the middle group `SO_2`
  is a split torus, and the parameter of `π` is carried by the weights `± e_m` rather than by a
  residual component);
* `π` has the block inducing model `(τ_k)_k, σ` (`IsBlockInducingModel`);
* `η` is the discriminant character of `d` (`IsDiscriminantCharacter`);
* for each block `k` and each coordinate `i` of `k` (`c.start k ≤ i < k`), the weight space
  `X (e_i)` is a tempered L-parameter `φ` of dimension `width k`, the L-parameter of `τ_k`
  under `cGL` through `W_F ≃ Tower.base F` (`IsGLParameterOf`), and `X (-e_i)` is equivalent
  to the dual of `φ`;
* the zero weight space `X 0` has the standard degree `2(m - c.last) + 2` of `G_-` and is,
  through `W_F`, the L-parameter of a tempered representative of the parameter `ψ`
  (`RepresentsTemperedParameter`);
* through the identification `e` of the identity subgroup of the group of the packet of `ψ` with
  `SO_{2(m - c.last) + 2}(F)`, `σ` maps nonzero and equivariantly into the restriction of a
  member of that packet (`RepresentsIdentityOccurrence`). -/
def IsTemperedBlockLeviParameter {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (s : StandardFlag m d) {K : Type q} [Field K] [CharZero K]
    [Algebra F.Carrier K] (ρ : K) (cGL : FullMap.{u, uP, uA} F)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (η : Option (Quadratic (localWeilGroup F)))
    (ψ : (evenIndex (m - s.cuts.last) η :
      Classification.Index (Quadratic (localWeilGroup F))).Param)
    (e : ((L.table (evenIndex (m - s.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).extension).group
      ((evenIndex (m - s.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).key ψ)).identity.toSubgroup ≃ₜ*
      points (m - s.cuts.last) d)
    (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic F s).M V)
    {W : s.cuts.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : s.cuts.ends, Representation ℂ (GL (Fin (s.cuts.width k)) F.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (points (m - s.cuts.last) d) U) : Prop :=
  s.wing = none ∧ (s.cuts.last = m → ¬ IsSquare (d : F.Carrier)) ∧
  IsBlockInducingModel F s π τ σ ∧ IsDiscriminantCharacter F d η ∧
  (∀ k : s.cuts.ends, ∀ i : Fin (m + 1), s.cuts.start k ≤ i.val → i.val < k.val →
    ∃ φ φ' : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (s.cuts.width k),
      X (restrict (Even.level s ρ) (axis i)) = ⟨s.cuts.width k, φ⟩ ∧
      X (restrict (Even.level s ρ) (-axis i)) = ⟨s.cuts.width k, φ'⟩ ∧
      TemperedL φ ∧ lClassOf φ' = lClassOf (dualL φ) ∧
      IsGLParameterOf F cGL (s.cuts.widthPNat k) (baseWeilEquiv F).toMulEquiv.toMonoidHom φ
        (τ k)) ∧
  (∃ φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
      (evenIndex (m - s.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).degree,
    X 0 = ⟨_, φ₀⟩ ∧
    ∃ φ : LRep .nonarchimedean (evenIndex (m - s.cuts.last) η :
          Classification.Index (Quadratic (localWeilGroup F))).Weil
        (evenIndex (m - s.cuts.last) η :
          Classification.Index (Quadratic (localWeilGroup F))).degree,
      RepresentsTemperedParameter (evenIndex (m - s.cuts.last) η) ψ φ ∧
      ∀ (w : (evenIndex (m - s.cuts.last) η :
          Classification.Index (Quadratic (localWeilGroup F))).Weil) (x : SL₂),
        φ.val (w, x) = φ₀.val (baseWeilEquiv F (CoTempered.ground _ w), x)) ∧
  RepresentsIdentityOccurrence (L.table (evenIndex (m - s.cuts.last) η :
      Classification.Index (Quadratic (localWeilGroup F))).extension)
    ((evenIndex (m - s.cuts.last) η :
      Classification.Index (Quadratic (localWeilGroup F))).key ψ) e σ

open Classical in
/-- The signed coordinate of the coordinate `i` of the split coordinates of `ρ` for the flag
`s`: `-e_m` for the last coordinate `i = m` when the wing of `s` is the opposite root `-ρ`
(`Even.Turned s ρ`), and `e_i` otherwise. These are the coordinates whose levels in
`Even.level s ρ` are minus the cut labels. -/
def wingAxis {F : Type u} [Field F] {K : Type q} [Field K] [Algebra F K] {m : ℕ} {d : Fˣ}
    (s : StandardFlag m d) (ρ : K) (i : Fin (m + 1)) : ClassicalTits.Lattice (m + 1) :=
  if i.val = m ∧ Even.Turned s ρ then -axis i else axis i

/-- Let `r` be a square root of `d` in `F` and `⟨c, some r⟩` the standard flag of the split
`SO_{2m+2}` (`points m d`) with cuts `c` and wing `r`, whose standard Levi subgroup is
`M = ∏_{k ∈ c.finish.ends} GL_{width k}(F)` (the last block, of the coordinates `c.last ≤ i ≤ m`,
embedded through the wing `r`). Through the wing inducing model `(τ_k)_k`, the weight spaces
`X χ` (`χ` a restricted standard weight of the Levi datum `Even.level ⟨c, some r⟩ ρ`, for a
field `K ⊇ F` and `ρ ∈ K`; parameters in matrix form over `ClassicalReflection.Tower.base F`)
are a tempered L-parameter of `π`:
* `π` has the wing inducing model `(τ_k)_k` (`IsWingInducingModel`);
* for each block `k` of `c.finish` and each coordinate `i` of `k`, with signed coordinate
  `ε_i = wingAxis ⟨c, some r⟩ ρ i` (`-e_m` for `i = m` when the wing is `-ρ`, and `e_i`
  otherwise), the weight space `X ε_i` is a tempered L-parameter `φ` of dimension `width k`,
  the L-parameter of `τ_k` under `cGL` through `W_F ≃ Tower.base F` (`IsGLParameterOf`), and
  `X (-ε_i)` is equivalent to the dual of `φ`;
* the zero weight space `X 0` is zero-dimensional. -/
def IsTemperedWingLeviParameter {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val}) {K : Type q} [Field K]
    [CharZero K] [Algebra F.Carrier K] (ρ : K) (cGL : FullMap.{u, uP, uA} F)
    (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic F (⟨c, some r⟩ : StandardFlag m d)).M V)
    {W : c.finish.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.finish.ends, Representation ℂ (GL (Fin (c.finish.width k)) F.Carrier) (W k)) :
    Prop :=
  IsWingInducingModel F c r π τ ∧
  (∀ k : c.finish.ends, ∀ i : Fin (m + 1), c.finish.start k ≤ i.val → i.val < k.val →
    ∃ φ φ' : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (c.finish.width k),
      X (restrict (Even.level (⟨c, some r⟩ : StandardFlag m d) ρ)
        (wingAxis (⟨c, some r⟩ : StandardFlag m d) ρ i)) = ⟨c.finish.width k, φ⟩ ∧
      X (restrict (Even.level (⟨c, some r⟩ : StandardFlag m d) ρ)
        (-wingAxis (⟨c, some r⟩ : StandardFlag m d) ρ i)) = ⟨c.finish.width k, φ'⟩ ∧
      TemperedL φ ∧ lClassOf φ' = lClassOf (dualL φ) ∧
      IsGLParameterOf F cGL (c.finish.widthPNat k) (baseWeilEquiv F).toMulEquiv.toMonoidHom φ
        (τ k)) ∧
  (X 0).1 = 0

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
