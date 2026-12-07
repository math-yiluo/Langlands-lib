import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTensor

/-!
# Exactness of archimedean `K`-finite block induction in one coefficient coordinate

For `F = ℝ` and `F = ℂ`, a block shape `B` of `N`, blocks `A_i` of `GL_{N_i}(F)`, exponents
`s` and a block index `j`, this module defines, for a subspace `W` of the `K_j`-finite vectors
of `A_j`, the subspace `I_j(W)` of the `K`-finite vectors of `I(A, s)` whose slices at all
points of `K` lie in the span of products of `K_i`-finite vectors of `A_i` for `i ≠ j` with a
vector of `W` in coordinate `j`. It states `BlockInductionSubquotientStatement`, the exactness
of normalized induction in coordinate `j` in the compact picture (Wallach 1988, §5.2):

1. for a `(𝔤, K_j)`-stable `W`, `I_j(W)` is `(𝔤, K)`-stable, and a surjective
   `(𝔤, K_j)`-map `a : A_j → b` induces a surjective `(𝔤, K)`-map
   `I(A, s) → I(A with b at j, s)` with kernel `I_j(ker a)`, applying `a` in coordinate `j`
   to every compact slice;
2. for stable `U ≤ W` and a surjective `(𝔤, K_j)`-map `a : b → W ⧸ U`, there is a surjective
   `(𝔤, K)`-map `I(A with b at j, s) → I_j(W) ⧸ I_j(U)`, bijective when `a` is, applying `a`
   in coordinate `j` to every compact slice modulo `U`.

See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

-- As in `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`: instances on
-- spaces of functions on `GL_n(F)` need reduction through the normed-ring instances of matrices.
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace BlockInductionSubquotient

/-! ### Restricted quotient actions -/

section Subquotient

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

/-- The subquotient `W ⧸ U` of `V` for subspaces `W` and `U`, formed as the quotient of `W` by
`W ∩ U` (that is, by `U.comap W.subtype`). -/
abbrev Subquotient (W U : Submodule ℂ V) : Type _ :=
  W ⧸ U.comap W.subtype

/-- The action of `K` on the subquotient `Subquotient W U` of a representation `ρ` with stable
subspaces `W` and `U`: the restriction of `ρ` to `W` followed by the quotient by the stable
subspace `W ∩ U` of `W`. -/
def subquotientRep (ρ : Representation ℂ K V) {W U : Submodule ℂ V}
    (hW : ∀ k : K, ∀ v ∈ W, ρ k v ∈ W) (hU : ∀ k : K, ∀ v ∈ U, ρ k v ∈ U) :
    Representation ℂ K (Subquotient W U) :=
  (ρ.subrepresentation W fun k v hv => hW k v hv).quotient (U.comap W.subtype)
    fun k v hv => hU k v hv

theorem subquotientRep_mk (ρ : Representation ℂ K V) {W U : Submodule ℂ V}
    (hW : ∀ k : K, ∀ v ∈ W, ρ k v ∈ W) (hU : ∀ k : K, ∀ v ∈ U, ρ k v ∈ U) (k : K) (w : W) :
    subquotientRep ρ hW hU k (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨ρ k w, hW k w w.2⟩ :=
  rfl

/-- The action of a Lie algebra `L` on the subquotient `Subquotient W U` of an action `π` with
stable subspaces `W` and `U`: the restriction of `π` to `W` followed by the quotient by
`W ∩ U`. -/
def subquotientLie (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {W U : Submodule ℂ V}
    (hW : ∀ X : L, ∀ v ∈ W, π X v ∈ W) (hU : ∀ X : L, ∀ v ∈ U, π X v ∈ U) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (Subquotient W U) where
  toFun X := (U.comap W.subtype).mapQ (U.comap W.subtype)
    (LinearMap.restrict (p := W) (q := W) (π X) (hW X)) fun v hv => hU X v hv
  map_add' X Y := by
    refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun v => ?_
    rw [LinearMap.add_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
      ← Submodule.Quotient.mk_add]
    congr 1
    ext
    simp [LinearMap.restrict_apply]
  map_smul' c X := by
    refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun v => ?_
    rw [LinearMap.smul_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, RingHom.id_apply,
      ← Submodule.Quotient.mk_smul]
    congr 1
    ext
    simp [LinearMap.restrict_apply]
  map_lie' {X Y} := by
    refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun v => ?_
    rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
      Submodule.mapQ_apply, Submodule.mapQ_apply, ← Submodule.Quotient.mk_sub]
    congr 1
    ext
    simp [LinearMap.restrict_apply, LieRing.of_associative_ring_bracket]

theorem subquotientLie_mk (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {W U : Submodule ℂ V}
    (hW : ∀ X : L, ∀ v ∈ W, π X v ∈ W) (hU : ∀ X : L, ∀ v ∈ U, π X v ∈ U) (X : L) (w : W) :
    subquotientLie π hW hU X (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨π X w, hW X w w.2⟩ :=
  rfl

end Subquotient

/-! ### The subspaces `I_j(W)` -/

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- The coefficient spaces of `I_j(W)`: the `K_i`-finite vectors of `A i` at `i ≠ j`, and at
`j` the subspace `W` of the `K_j`-finite vectors of `A j`, as a space of functions on
`GL_{N_j}(F)`. -/
def coordinateSpaces (A : Blocks F B) (j : Fin B.length) (W : Submodule ℂ (A j).KFinite) :
    ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ) :=
  Function.update (fun i => (A i).KFinite) j (W.map (A j).KFinite.subtype)

/-- `I_j(W)`: the `K`-finite vectors `f` of `I(A, s)` whose slice `slice B s f k` at every
`k ∈ K` lies in `LeviTensor.leviSpan (coordinateSpaces A j W)`, the span of the products
`m ↦ ∏_i w_i(m_i)` with `w_i` a `K_i`-finite vector of `A i` for `i ≠ j` and `w_j ∈ W`. It is
the preimage under the compact picture `compactRestriction` of the functions on `K` with
values in that span. -/
def inducedCoordinate (A : Blocks F B) (s : Fin B.length → ℂ) (j : Fin B.length)
    (W : Submodule ℂ (A j).KFinite) : Submodule ℂ (inducedKFinite A s) :=
  (Submodule.pi Set.univ fun _ : unitaryCompact F N =>
    LeviTensor.leviSpan (coordinateSpaces A j W)).comap compactRestriction

theorem mem_inducedCoordinate {A : Blocks F B} {s : Fin B.length → ℂ} {j : Fin B.length}
    {W : Submodule ℂ (A j).KFinite} {f : inducedKFinite A s} :
    f ∈ inducedCoordinate A s j W ↔ ∀ k : unitaryCompact F N,
      slice B s (f : Langlands.GeneralLinear N F → ℂ) k ∈
        LeviTensor.leviSpan (coordinateSpaces A j W) := by
  simp only [inducedCoordinate, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ,
    forall_const]
  rfl

/-- The family of operators with `L` at the coordinate `j` and the identity at every other
coordinate; `LeviTensor.tensorOp (coordinateOperator j L)` applies `L` in the `j`-th
variable of a function on the block Levi. -/
def coordinateOperator (j : Fin B.length)
    (L : (Langlands.GeneralLinear (B.size j) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size j) F → ℂ)) :
    ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ) :=
  Function.update (fun _ => LinearMap.id) j L

end BlockInductionSubquotient

open BlockInductionSubquotient

/-- Clause 1 for one field: for `W` stable under the actions of `K_j` and of
`ℂ ⊗_ℝ 𝔤𝔩_{N_j}(F)` on `(A j).KFinite`, `I_j(W)` is stable under `inducedRep A s` and
`inducedLie A s`; and a surjective `(𝔤, K_j)`-map `a : (A j).KFinite → b.KFinite` gives a
surjective `(𝔤, K)`-map `Φ : I(A, s) → I(A with b at j, s)` with kernel `I_j(ker a)` that sends
the slice of `f` at every `k ∈ K` to `⊗_i L_i` of it, with `L_j` any linear extension of `a`
to all functions on `GL_{N_j}(F)` and `L_i` the identity for `i ≠ j`. -/
def BlockInductionKernelFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (A : Blocks F B) (s : Fin B.length → ℂ) (j : Fin B.length),
    (∀ W : Submodule ℂ (A j).KFinite, IsGKSubmodule (A j).gkRep (A j).gkLie W →
      IsGKSubmodule (inducedRep A s) (inducedLie A s) (inducedCoordinate A s j W)) ∧
    ∀ (b : Block F (B.size j)) (a : (A j).KFinite →ₗ[ℂ] b.KFinite),
      a ∈ HarishChandraPair.coefficientIntertwiners (A j).gkRep (A j).gkLie b.gkRep b.gkLie →
      Function.Surjective a →
      ∃ Φ : InducedMap A s (Function.update A j b) s,
        Function.Surjective Φ.1 ∧
        LinearMap.ker Φ.1 = inducedCoordinate A s j (LinearMap.ker a) ∧
        ∀ L : (Langlands.GeneralLinear (B.size j) F → ℂ) →ₗ[ℂ]
            (Langlands.GeneralLinear (B.size j) F → ℂ),
          (∀ v : (A j).KFinite,
            L (v : Langlands.GeneralLinear (B.size j) F → ℂ) =
              ((a v : b.KFinite) : Langlands.GeneralLinear (B.size j) F → ℂ)) →
          ∀ (f : inducedKFinite A s) (k : unitaryCompact F N),
            slice B s ((Φ.1 f : inducedKFinite (Function.update A j b) s) :
                Langlands.GeneralLinear N F → ℂ) k =
              LeviTensor.tensorOp (coordinateOperator j L)
                (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)

/-- Clause 2 for one field: let `U ≤ W` be subspaces of `(A j).KFinite` stable under the
actions of `K_j` and `ℂ ⊗_ℝ 𝔤𝔩_{N_j}(F)`, and `a : b.KFinite → W ⧸ U` a surjective
`(𝔤, K_j)`-map into the restricted quotient actions. Given that `I_j(W)` and `I_j(U)` are
`(𝔤, K)`-stable (which `BlockInductionKernelFor` asserts; the proofs `hIW`, `hIU` only build
the restricted quotient actions), there is a surjective `(𝔤, K)`-map
`Ψ : I(A with b at j, s) → I_j(W) ⧸ I_j(U)`, bijective when `a` is bijective, such that for
every linear lift `L` of `a` (a linear map on functions on `GL_{N_j}(F)` sending each `v` of
`b.KFinite` into `W` with class `a v`) and every representative `f ∈ I_j(W)` of `Ψ h`, the
slice of `f` at each `k ∈ K` differs from `⊗_i L_i` of the slice of `h` (with `L_j = L` and the
identity elsewhere) by an element of the span of products with `j`-th factor in `U`. -/
def BlockInductionQuotientFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (A : Blocks F B) (s : Fin B.length → ℂ) (j : Fin B.length)
    (W U : Submodule ℂ (A j).KFinite) (hW : IsGKSubmodule (A j).gkRep (A j).gkLie W)
    (hU : IsGKSubmodule (A j).gkRep (A j).gkLie U), U ≤ W →
    ∀ (b : Block F (B.size j)) (a : b.KFinite →ₗ[ℂ] Subquotient W U),
      a ∈ HarishChandraPair.coefficientIntertwiners b.gkRep b.gkLie
        (subquotientRep (A j).gkRep hW.1 hU.1) (subquotientLie (A j).gkLie hW.2 hU.2) →
      Function.Surjective a →
      ∀ (hIW : IsGKSubmodule (inducedRep A s) (inducedLie A s) (inducedCoordinate A s j W))
        (hIU : IsGKSubmodule (inducedRep A s) (inducedLie A s) (inducedCoordinate A s j U)),
      ∃ Ψ : inducedKFinite (Function.update A j b) s →ₗ[ℂ]
          Subquotient (inducedCoordinate A s j W) (inducedCoordinate A s j U),
        Ψ ∈ HarishChandraPair.coefficientIntertwiners (inducedRep (Function.update A j b) s)
          (inducedLie (Function.update A j b) s)
          (subquotientRep (inducedRep A s) hIW.1 hIU.1)
          (subquotientLie (inducedLie A s) hIW.2 hIU.2) ∧
        Function.Surjective Ψ ∧
        (Function.Bijective a → Function.Bijective Ψ) ∧
        ∀ L : (Langlands.GeneralLinear (B.size j) F → ℂ) →ₗ[ℂ]
            (Langlands.GeneralLinear (B.size j) F → ℂ),
          (∀ v : b.KFinite, ∃ w : W,
            ((w : (A j).KFinite) : Langlands.GeneralLinear (B.size j) F → ℂ) =
                L (v : Langlands.GeneralLinear (B.size j) F → ℂ) ∧
              Submodule.Quotient.mk w = a v) →
          ∀ (h : inducedKFinite (Function.update A j b) s) (f : inducedCoordinate A s j W),
            Ψ h = Submodule.Quotient.mk f →
            ∀ k : unitaryCompact F N,
              slice B s ((f : inducedKFinite A s) : Langlands.GeneralLinear N F → ℂ) k -
                  LeviTensor.tensorOp (coordinateOperator j L)
                    (slice B s (h : Langlands.GeneralLinear N F → ℂ) k) ∈
                LeviTensor.leviSpan (coordinateSpaces A j U)

/-- **Exactness of `K`-finite block induction in one coordinate**, for `GL_N(ℝ)` and
`GL_N(ℂ)`: the kernel clause `BlockInductionKernelFor` and the quotient clause
`BlockInductionQuotientFor`, for `F = ℝ` and for `F = ℂ`. See the paired Markdown. -/
def BlockInductionSubquotientStatement : Prop :=
  (BlockInductionKernelFor ℝ ∧ BlockInductionQuotientFor ℝ) ∧
    (BlockInductionKernelFor ℂ ∧ BlockInductionQuotientFor ℂ)

end Langlands.NormalizedIntertwining.Archimedean
