import Langlands.Representation.Clifford.Classes
import Langlands.Representation.Clifford.Coinduction
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Category.FiniteIndexSemisimplicity
import Langlands.Representation.CuspidalSupport.NormalRestrictionCovariance
import Langlands.Representation.Induction.PermutationInvariants
import Langlands.Weil.Representation.Induction
import Langlands.Weil.Representation.InductionSemisimplicityProof
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Coinduction from a normal subgroup of finite index with an isotypic result

Let `K` be a normal subgroup of finite index `c` of a group `L` and `U` a complex representation of
`K` isomorphic to all its conjugates. The restriction to `K` of the coinduction `Q` of `U` to `L`
is the direct sum of the conjugates of `U` over the cosets, hence of `c` copies of `U` (Mackey).
If `U` is semisimple, so is `Q` (averaging over the cosets). If moreover `U` is finitely
generated and every irreducible subrepresentation of `Q` that receives a nonzero `K`-intertwiner
from `U` has a nonzero intertwiner to a fixed irreducible representation `τ` of `L`, then `Q` is
a finite direct sum of copies of `τ`, and restricting to `K` gives `τ|_K^k ≅ U^c` for some `k`.
-/

noncomputable section

namespace Langlands.Clifford

open Representation
open Langlands.FiniteRepresentation.Induction (Cosets coset factor coset_out factor_out
  factor_mul_out coset_mul factor_mul)

universe uL uW uV uι

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

section Pi

variable {G : Type*} [Group G] {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)]

/-- The product of a family of representations, acting componentwise. -/
def piRepresentation (ρ : ∀ i, Representation ℂ G (V i)) : Representation ℂ G (∀ i, V i) where
  toFun g := LinearMap.pi fun i => ρ i g ∘ₗ LinearMap.proj i
  map_one' := by
    ext v i
    simp
  map_mul' g h := by
    ext v i
    simp

theorem piRepresentation_apply (ρ : ∀ i, Representation ℂ G (V i)) (g : G) (v : ∀ i, V i)
    (i : ι) : piRepresentation ρ g v i = ρ i g (v i) := rfl

/-- Componentwise equivalences give an equivalence of the products. -/
def piRepresentationCongr {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {ρ : ∀ i, Representation ℂ G (V i)} {σ : ∀ i, Representation ℂ G (W i)}
    (e : ∀ i, (ρ i).Equiv (σ i)) : (piRepresentation ρ).Equiv (piRepresentation σ) :=
  Representation.Equiv.mk (LinearEquiv.piCongrRight fun i => (e i).toLinearEquiv) fun g => by
    ext v i
    change (e i) (ρ i g (v i)) = σ i g ((e i) (v i))
    exact Representation.IntertwiningMap.isIntertwining _ _ (e i).toIntertwiningMap g (v i)

/-- Reindexing the copies of a single representation. -/
def piRepresentationReindex {ι' : Type*} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : ι ≃ ι') (ρ : Representation ℂ G W) :
    (piRepresentation fun _ : ι => ρ).Equiv (piRepresentation fun _ : ι' => ρ) :=
  Representation.Equiv.mk (LinearEquiv.funCongrLeft ℂ W f.symm) fun g => by
    ext v i
    rfl

/-- The projection of a product representation onto one factor. -/
def piProj (ρ : ∀ i, Representation ℂ G (V i)) (i : ι) :
    IntertwiningMap (piRepresentation ρ) (ρ i) where
  toLinearMap := LinearMap.proj i
  isIntertwining' _ := LinearMap.ext fun _ => rfl

/-- As a module over the group algebra, a product representation is the product of the modules
of its factors. -/
def piAsModuleEquiv (ρ : ∀ i, Representation ℂ G (V i)) :
    (piRepresentation ρ).asModule ≃ₗ[MonoidAlgebra ℂ G] ∀ i, (ρ i).asModule :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun i => IntertwiningMap.equivLinearMapAsModule _ _ (piProj ρ i))
    ⟨fun _ _ h => funext fun i => congrFun h i, fun v => ⟨v, rfl⟩⟩

/-- A finite product of semisimple representations is semisimple. -/
theorem isSemisimpleRepresentation_piRepresentation [Finite ι]
    {ρ : ∀ i, Representation ℂ G (V i)} (h : ∀ i, IsSemisimpleRepresentation (ρ i)) :
    IsSemisimpleRepresentation (piRepresentation ρ) := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  have : ∀ i, IsSemisimpleModule (MonoidAlgebra ℂ G) (ρ i).asModule := fun i =>
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).1 (h i)
  exact IsSemisimpleModule.congr (piAsModuleEquiv ρ)

/-- A finite product of finitely generated representations is finitely generated over the group
algebra. -/
theorem finite_asModule_piRepresentation [Finite ι] {ρ : ∀ i, Representation ℂ G (V i)}
    (h : ∀ i, Module.Finite (MonoidAlgebra ℂ G) (ρ i).asModule) :
    Module.Finite (MonoidAlgebra ℂ G) (piRepresentation ρ).asModule :=
  Module.Finite.equiv (piAsModuleEquiv ρ).symm

end Pi

section Generic

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An isomorphism of modules over the group algebra is an equivalence of representations. -/
def equivOfAsModule {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (e : ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] σ.asModule) :
    ρ.Equiv σ :=
  let f := (IntertwiningMap.equivLinearMapAsModule ρ σ).symm e.toLinearMap
  { f with
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv }

/-- The restriction of a product representation is the product of the restrictions. -/
def piRepresentationComp {G' : Type*} [Group G'] {ι : Type*} {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (ρ : ∀ i, Representation ℂ G (W i))
    (φ : G' →* G) :
    Representation.Equiv ((piRepresentation ρ).comp φ)
      (piRepresentation fun i => (ρ i).comp φ) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun _ => rfl

/-- A representation is finitely generated over the group algebra as soon as its restriction to
a subgroup is finitely generated over the group algebra of the subgroup. -/
theorem finite_asModule_of_comp_subtype (K : Subgroup G) (ρ : Representation ℂ G V)
    (h : Module.Finite (MonoidAlgebra ℂ K) (Representation.asModule (ρ.comp K.subtype))) :
    Module.Finite (MonoidAlgebra ℂ G) ρ.asModule := by
  obtain ⟨s, hs⟩ := h.1
  let s' : Finset ρ.asModule := s
  refine ⟨⟨s', ?_⟩⟩
  let N : Submodule (MonoidAlgebra ℂ G) ρ.asModule :=
    Submodule.span (MonoidAlgebra ℂ G) (s' : Set ρ.asModule)
  let Y : Subrepresentation ρ := Subrepresentation.ofSubmodule' N
  let Y' : Subrepresentation (ρ.comp K.subtype) :=
    ⟨Y.toSubmodule, fun κ _ hv => Y.apply_mem_toSubmodule (κ : G) hv⟩
  have hle : Submodule.span (MonoidAlgebra ℂ K)
      (s : Set (Representation.asModule (ρ.comp K.subtype))) ≤
      Subrepresentation.asSubmodule Y' :=
    Submodule.span_le.mpr fun x hx => (Submodule.subset_span hx : x ∈ N)
  rw [hs] at hle
  rw [eq_top_iff]
  intro x _
  have hx : (show Representation.asModule (ρ.comp K.subtype) from x) ∈
      Subrepresentation.asSubmodule Y' := hle Submodule.mem_top
  exact hx

/-- The projection onto a subrepresentation along a complementary subrepresentation. -/
def projOfIsCompl {ρ : Representation ℂ G V} {Y Y' : Subrepresentation ρ} (h : IsCompl Y Y') :
    IntertwiningMap ρ Y.toRepresentation where
  toLinearMap := Y.toSubmodule.projectionOnto Y'.toSubmodule
    (FiniteIndexSemisimplicity.isCompl_toSubmodule h)
  isIntertwining' g := by
    have hc := FiniteIndexSemisimplicity.isCompl_toSubmodule h
    apply LinearMap.ext
    intro v
    have hv : v ∈ Y.toSubmodule ⊔ Y'.toSubmodule := by
      rw [hc.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    have hga : ρ g a ∈ Y.toSubmodule := Y.apply_mem_toSubmodule g ha
    have hgb : ρ g b ∈ Y'.toSubmodule := Y'.apply_mem_toSubmodule g hb
    simp only [LinearMap.comp_apply, map_add,
      Submodule.projectionOnto_apply_of_mem_left hc ha,
      Submodule.projectionOnto_apply_of_mem_left hc hga,
      Submodule.projectionOnto_apply_of_mem_right hc hb,
      Submodule.projectionOnto_apply_of_mem_right hc hgb, add_zero, map_zero]
    rfl

theorem projOfIsCompl_apply_of_mem {ρ : Representation ℂ G V} {Y Y' : Subrepresentation ρ}
    (h : IsCompl Y Y') {v : V} (hv : v ∈ Y) : projOfIsCompl h v = ⟨v, hv⟩ :=
  Submodule.projectionOnto_apply_of_mem_left _ hv

end Generic

section Mackey

variable {L : Type uL} [Group L] (K : Subgroup L) [K.Normal]
  {W : Type uW} [AddCommGroup W] [Module ℂ W] (U : Representation ℂ K W)

/-- The conjugate `κ ↦ U (x κ x⁻¹)` of a representation of a normal subgroup. -/
def conjugateRepresentation (x : L) : Representation ℂ K W :=
  U.comp (MulAut.conjNormal x).toMonoidHom

theorem conjugateRepresentation_apply (x : L) (κ : K) :
    conjugateRepresentation K U x κ = U (MulAut.conjNormal x κ) := rfl

/-- Mackey's formula for a normal subgroup: the restriction to `K` of the coinduction of `U` is
the product, over the right cosets of `K`, of the conjugates of `U` by the chosen
representatives. The equivalence evaluates an equivariant function at the representatives. -/
def coindRestrictionEquiv :
    Representation.Equiv ((U.coind K.subtype).comp K.subtype)
      (piRepresentation fun q : Cosets K => conjugateRepresentation K U q.out) :=
  Representation.Equiv.mk
    { toFun := fun f q => f.1 q.out
      invFun := fun v =>
        ⟨fun g => U (factor K g) (v (coset K g)), by
          intro s g
          simp only [Subgroup.coe_subtype, coset_mul, factor_mul, map_mul]
          rfl⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext g
        exact (f.property (factor K g) (coset K g).out).symm.trans
          (congrArg f.val (factor_mul_out K g))
      right_inv := fun v => by
        funext q
        change U (factor K q.out) (v (coset K q.out)) = v q
        rw [factor_out, map_one, Module.End.one_apply, coset_out]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun κ => by
      ext f q
      change f.1 (q.out * (κ : L)) = U (MulAut.conjNormal q.out κ) (f.1 q.out)
      have hmem : q.out * (κ : L) * q.out⁻¹ ∈ K := ‹K.Normal›.conj_mem _ κ.2 _
      have h := f.2 ⟨_, hmem⟩ q.out
      have hc : (MulAut.conjNormal q.out κ : K) = ⟨_, hmem⟩ := by
        apply Subtype.ext
        rw [MulAut.conjNormal_apply]
      rw [hc]
      simp only [Subgroup.coe_subtype, inv_mul_cancel_right] at h
      exact h

/-- Right cosets of a subgroup of finite index, enumerated. -/
def cosetsEquivFin [K.FiniteIndex] : Cosets K ≃ Fin K.index :=
  (QuotientGroup.quotientRightRelEquivQuotientLeftRel K).trans (Finite.equivFin (L ⧸ K))

/-- If every conjugate of `U` is isomorphic to `U`, the restriction to `K` of the coinduction of
`U` is the product of `[L : K]` copies of `U`. -/
def coindRestrictionEquivPi [K.FiniteIndex]
    (hconj : ∀ x : L, (conjugateRepresentation K U x).Equiv U) :
    Representation.Equiv ((U.coind K.subtype).comp K.subtype)
      (piRepresentation fun _ : Fin K.index => U) :=
  (coindRestrictionEquiv K U).trans
    ((piRepresentationCongr (ρ := fun q : Cosets K => conjugateRepresentation K U q.out)
        (σ := fun _ => U) fun q => hconj q.out).trans
      (piRepresentationReindex (cosetsEquivFin K) U))

end Mackey

section Frobenius

variable {L : Type uL} [Group L] {K : Subgroup L}
  {W : Type uW} [AddCommGroup W] [Module ℂ W] {U : Representation ℂ K W}

/-- A nonzero intertwiner out of the coinduction from a subgroup of finite index is nonzero on
some function supported on the subgroup. -/
theorem exists_apply_extendByZero_ne_zero [K.FiniteIndex] {V' : Type*}
    [AddCommMonoid V'] [Module ℂ V'] {σ : Representation ℂ L V'}
    {F : IntertwiningMap (U.coind K.subtype) σ} (hF : F ≠ 0) :
    ∃ v : W, F (extendByZero K U v) ≠ 0 := by
  by_contra h
  push Not at h
  apply hF
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  change F f = 0
  conv_lhs => rw [← sum_coind_extendByZero (H := K) (θ := U) f]
  rw [map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Representation.IntertwiningMap.isIntertwining, h, map_zero]

end Frobenius

section Isotypic

variable {L : Type uL} [Group L] (K : Subgroup L) [K.Normal] [K.FiniteIndex]
  {W : Type uW} [AddCommGroup W] [Module ℂ W] (U : Representation ℂ K W)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ L V)

/-- The space of the coinduction of a complex representation is an additive group. Instance search
does not find this structure by itself, because the semiring structure of `ℂ` recorded in
`coindV` is not syntactically the one underlying `Submodule.addCommGroup`. -/
local instance coindVAddCommGroup : AddCommGroup (coindV K.subtype U) :=
  Submodule.addCommGroup _

/-- **Coinduction with isotypic result.** Let `K` be a normal subgroup of finite index of `L`
and `U` a semisimple, finitely generated representation of `K` isomorphic to all its
conjugates, and let `τ` be an irreducible representation of `L`. Suppose that every minimal
nonzero subrepresentation of the coinduction of `U` to `L` that receives a nonzero
`K`-intertwiner from `U` has a nonzero intertwiner to `τ`. Then for some `k` the product of
`k` copies of the restriction of `τ` to `K` is isomorphic to the product of `[L : K]` copies
of `U`. -/
theorem exists_piRepresentation_equiv_of_coind
    (hU : IsSemisimpleRepresentation U)
    (hfin : Module.Finite (MonoidAlgebra ℂ K) U.asModule)
    (hconj : ∀ x : L, Nonempty ((conjugateRepresentation K U x).Equiv U))
    (hτ : τ.IsIrreducible)
    (hY : ∀ Y : Subrepresentation (U.coind K.subtype), IsAtom Y →
      (∃ T : IntertwiningMap U (Y.toRepresentation.comp K.subtype), T ≠ 0) →
        ∃ F : IntertwiningMap Y.toRepresentation τ, F ≠ 0) :
    ∃ k : ℕ, Nonempty (Representation.Equiv
      (piRepresentation fun _ : Fin k => τ.comp K.subtype)
      (piRepresentation fun _ : Fin K.index => U)) := by
  classical
  let Q := U.coind K.subtype
  let e₁ := coindRestrictionEquivPi K U fun x => (hconj x).some
  have hQK : IsSemisimpleRepresentation (Q.comp K.subtype) :=
    (Langlands.Weil.InductionSemisimplicity.semisimple_equiv e₁).2
      (isSemisimpleRepresentation_piRepresentation fun _ => hU)
  have hQ : IsSemisimpleRepresentation Q :=
    finiteIndexSemisimplicityAscent ℂ L _ K Q hQK
  have hQKfin : Module.Finite (MonoidAlgebra ℂ K) (Representation.asModule (Q.comp K.subtype)) := by
    have := finite_asModule_piRepresentation (G := K) (ρ := fun _ : Fin K.index => U)
      fun _ => hfin
    exact Module.Finite.equiv (Langlands.Induction.asModuleLinearEquiv e₁).symm
  have hQfin : Module.Finite (MonoidAlgebra ℂ L) Q.asModule :=
    finite_asModule_of_comp_subtype K Q hQKfin
  have : IsSemisimpleModule (MonoidAlgebra ℂ L) Q.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule Q).1 hQ
  have hiso : IsIsotypicOfType (MonoidAlgebra ℂ L) Q.asModule τ.asModule := by
    intro m hm
    let Y : Subrepresentation Q := Subrepresentation.ofSubmodule' m
    have hm' : IsAtom m :=
      (isSimpleModule_iff_isAtom (R := MonoidAlgebra ℂ L) (M := Q.asModule) (m := m)).mp hm
    have hatom : IsAtom Y :=
      (Subrepresentation.subrepresentationSubmoduleOrderIso.isAtom_iff Y).mp hm'
    have : ComplementedLattice (Subrepresentation Q) := hQ
    obtain ⟨Y', hY'⟩ := exists_isCompl Y
    have hF : projOfIsCompl hY' ≠ 0 := by
      have hne : Y.toSubmodule ≠ ⊥ := fun h0 =>
        hatom.1 (Subrepresentation.toSubmodule_injective h0)
      obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hne
      intro h0
      have h1 : projOfIsCompl hY' y = (0 : IntertwiningMap Q Y.toRepresentation) y :=
        congrArg (fun T : IntertwiningMap Q Y.toRepresentation => T y) h0
      rw [projOfIsCompl_apply_of_mem hY' hy] at h1
      exact hy0 (congrArg Subtype.val h1)
    obtain ⟨v, hv⟩ := exists_apply_extendByZero_ne_zero hF
    obtain ⟨F, hF0⟩ := hY Y hatom
      ⟨(restrictIntertwining K.subtype (projOfIsCompl hY')).comp
        (extendByZeroIntertwining (H := K) (θ := U)), fun h0 => hv (by
          have h1 := congrArg (fun T : IntertwiningMap U (Y.toRepresentation.comp K.subtype) =>
            T v) h0
          exact h1)⟩
    let c : m ≃ₗ[MonoidAlgebra ℂ L] Y.toRepresentation.asModule :=
      (Langlands.NormalRestrictionOrbit.subrepresentationAsModuleEquiv Y).symm
    let f : m →ₗ[MonoidAlgebra ℂ L] τ.asModule :=
      (IntertwiningMap.equivLinearMapAsModule _ _ F).comp c.toLinearMap
    have hf : f ≠ 0 := by
      intro h0
      apply hF0
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro y
      have h1 := LinearMap.congr_fun h0 (c.symm y)
      have h2 : f (c.symm y) = F y := by
        change IntertwiningMap.equivLinearMapAsModule _ _ F (c (c.symm y)) = F y
        exact congrArg (IntertwiningMap.equivLinearMapAsModule _ _ F) (c.apply_symm_apply y)
      rw [h2, LinearMap.zero_apply] at h1
      exact h1
    have : IsSimpleModule (MonoidAlgebra ℂ L) τ.asModule :=
      (irreducible_iff_isSimpleModule_asModule τ).mp hτ
    have hb : Function.Bijective f :=
      (LinearMap.bijective_or_eq_zero (R := MonoidAlgebra ℂ L) (M := m) (N := τ.asModule)
        f).resolve_right hf
    exact ⟨LinearEquiv.ofBijective f hb⟩
  obtain ⟨k, ⟨eQ⟩⟩ := hiso.linearEquiv_fun
  refine ⟨k, ⟨?_⟩⟩
  let e₂ : Q.Equiv (piRepresentation fun _ : Fin k => τ) :=
    equivOfAsModule (eQ.trans (piAsModuleEquiv fun _ : Fin k => τ).symm)
  exact (piRepresentationComp (fun _ : Fin k => τ) K.subtype).symm.trans
    ((equivComp e₂ K.subtype).symm.trans e₁)

end Isotypic

end Langlands.Clifford
