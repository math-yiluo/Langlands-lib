import Langlands.Ngo.Nonstandard.DiagonalGerms
import Langlands.Ngo.Nonstandard.ResidueCaps

/-! # Linear lifts of Tate generators for simultaneous specialization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u w
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting Support Langlands.AlgebraicGeometry

section Linear
variable {F V L M : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup L] [Module F L] [AddCommGroup M] [Module F M]
    [Module (ExteriorAlgebra F V) M] [IsScalarTower F (ExteriorAlgebra F V) M]
    (q : L →ₗ[F] V) (D : L →ₗ[F] Module.End F M)

/-- The full Tate vectors that act on the ambient module by the generator
of their quotient class. -/
def capLiftSpace : Submodule F L where
  carrier := {t | ∀ z, D t z = ExteriorAlgebra.ι F (q t) • z}
  zero_mem' := by intro z; simp
  add_mem' {t u} ht hu := by
    intro z
    rw [map_add, LinearMap.add_apply, ht z, hu z, map_add, map_add, add_smul]
  smul_mem' a t ht := by
    intro z
    rw [map_smul, LinearMap.smul_apply, ht z, map_smul, map_smul, smul_assoc]

theorem mem_capLiftSpace (t : L) :
    t ∈ capLiftSpace q D ↔ ∀ z, D t z = ExteriorAlgebra.ι F (q t) • z := Iff.rfl

/-- Pointwise lifts of exterior generators admit a simultaneous linear choice. -/
theorem exists_linear_cap_lift
    (lifts : ∀ v, ∃ t, q t = v ∧ ∀ z, D t z = ExteriorAlgebra.ι F v • z) :
    ∃ β : V →ₗ[F] L, q.comp β = LinearMap.id ∧ ∀ v, β v ∈ capLiftSpace q D := by
  let S := capLiftSpace q D
  have surj : Function.Surjective (q.comp S.subtype) := by
    intro v
    obtain ⟨t, rfl, ht⟩ := lifts v
    exact ⟨⟨t, ht⟩, rfl⟩
  obtain ⟨a, ha⟩ := (q.comp S.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr surj)
  exact ⟨S.subtype.comp a, ha, fun v => (a v).property⟩

end Linear

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {A C : Db ℓ X} {T : Modules ℓ X}
    {B P : ℤ → Heart ℓ X} {c : Retract C A} {s : ∀ n, Retract (B n) (P n)}
    {x y : X} {k : ℤ} {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    {e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)}
    {e' : stalkTotal ℓ C y ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P y (-j)}
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    {q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V}
    {D : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x)}

/-- The special diagonal of a compatible lift needs no weight vanishing. -/
theorem capLiftSpace_block
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • z) = a • stalkTotalMap ℓ x c.i z)
    (block : SupportCapBlock ℓ s x e V) {t : (fiber ℓ X x).obj T} (ht : t ∈ capLiftSpace q D)
    (j : ℤ) (v : supportRow ℓ B x (-j)) :
    capRowOut c s e j (D t (capRowIn c s e j v)) = ExteriorAlgebra.ι (PadicAlgCl ℓ) (q t) • v := by
  let R := fun j : ℤ => supportRow ℓ P x (-j)
  let z := e.symm (DirectSum.of R j (supportRowMap ℓ x (-j) (fun n => (s n).i) v))
  let p := supportRowMap ℓ x (-j) fun n => (s n).r
  let l := ExteriorAlgebra.ι (PadicAlgCl ℓ) (q t)
  rw [(mem_capLiftSpace q D t).mp ht]
  change p (e (stalkTotalMap ℓ x c.r (l • stalkTotalMap ℓ x c.i z)) j) = l • v
  rw [← inc, stalkTotalMap_leftInverse x c]
  exact (block j l v).symm

variable [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ A y)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ C y)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)]
    {r : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] W}
    {E : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A y)}
    {Y U : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y]
    [IsLocallyNoetherian U] [CompactSpace U] [IrreducibleSpace U] [IsRegular U]
    [TopologicalSpace.NoetherianSpace U] {F : Type u} [Field F] {d : ℕ}
    {Γ : Type w} [Group Γ]

/-- A common endomorphism for the two ambient diagonal blocks gives the
intermediate comparison for a linear section of the special quotient. -/
theorem HasIntermediateCaps.of_diagonal
    (lifts : ∀ v, ∃ t, q t = v ∧ ∀ z, D t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • z)
    (lifts' : ∀ w, ∃ t, r t = w ∧ ∀ z, E t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • z) = a • stalkTotalMap ℓ x c.i z)
    (inc' : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (z : stalkTotal ℓ C y),
      stalkTotalMap ℓ y c.i (a • z) = a • stalkTotalMap ℓ y c.i z)
    (block : SupportCapBlock ℓ s x e V) (block' : SupportCapBlock ℓ s y e' W)
    (kill : KillsAffineBlock c s e' k r E)
    (σ : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] (fiber ℓ X y).obj T)
    (a : U ⟶ Spec (.of F)) (hd : topologicalKrullDim U = (d : ℕ∞))
    {j : U ⟶ Y} [IsOpenImmersion j] {h : PreservesHeart ℓ j}
    {I : Heart ℓ U ⥤ Heart ℓ Y} {R : Heart ℓ Y}
    (ext : IsIntermediateExtension (restrictHeart ℓ j h) I) (noB : NoBoundary (restrictHeart ℓ j h) R)
    (lisse : LisseCohomology ℓ ((restrictHeart ℓ j h).obj R).obj)
    {b : U} {o : Y} {n : ℤ}
    (g : (heartStalk ℓ b (-k + n)).obj ((restrictHeart ℓ j h).obj R) ≃ₗ[PadicAlgCl ℓ]
      supportRow ℓ B y (-k))
    (f : ∀ m, (heartStalk ℓ o (m + n)).obj R ≃ₗ[PadicAlgCl ℓ] supportRow ℓ B x m)
    {ψ : Representation (PadicAlgCl ℓ) Γ (supportRow ℓ B y (-k))}
    (hb : IsGenericPoint b Set.univ) (deg : -k + n = -(d : ℤ))
    (test : RealizesResiduePull b ((restrictHeart ℓ j h).obj R) (-k + n) ψ g)
    (common : ∀ t ∈ capLiftSpace q D, ∃ u : End R,
      (∀ z, g (((heartStalk ℓ b (-k + n)).map ((restrictHeart ℓ j h).map u.asHom)).hom z) =
        capRowOut c s e' k (E (σ t) (capRowIn c s e' k (g z)))) ∧
      ∀ i z, f (-i) (((heartStalk ℓ o (-i + n)).map u.asHom).hom z) =
        capRowOut c s e i (D t (capRowIn c s e i (f (-i) z)))) :
    ∃ β : V →ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T,
      q.comp β = LinearMap.id ∧ HasIntermediateCaps ℓ B x y (-k) ψ ((r.comp σ).comp β) := by
  obtain ⟨β, right, mem⟩ := exists_linear_cap_lift q D lifts
  refine ⟨β, right, HasIntermediateCaps.of_residuePull a hd ext noB lisse g f hb deg test ?_⟩
  intro v
  obtain ⟨u, gen, spec⟩ := common (β v) (mem v)
  refine ⟨u, fun z => (gen z).trans (kill.cap lifts' inc' block' (σ (β v)) (g z)).symm, ?_⟩
  intro m
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, m = -i := ⟨-m, (neg_neg m).symm⟩
  intro z
  have eq : q (β v) = v := DFunLike.congr_fun right v
  rw [spec, capLiftSpace_block inc block (mem v), eq]

end Langlands.Ngo.Nonstandard
