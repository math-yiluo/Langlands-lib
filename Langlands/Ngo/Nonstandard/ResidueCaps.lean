import Langlands.Ngo.Nonstandard.ResidueMonodromy

/-! # Extending generic intertwiners by a test on ordinary stalks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

universe u v w
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open LisseMonodromy
open scoped CategoryTheory.Obj DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting Support Langlands.AlgebraicGeometry

attribute [local instance 30000] Geometry.Perverse.adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}} {Γ : Type w} [Group Γ]
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]

/-- Each pullback on the ordinary fibre is realized by an element of
the chosen representation, using the specified identification of fibres. -/
def RealizesResiduePull (b : U) (K : Heart ℓ U) (m : ℤ)
    (ψ : Representation (PadicAlgCl ℓ) Γ V)
    (e : (heartStalk ℓ b m).obj K ≃ₗ[PadicAlgCl ℓ] V) : Prop :=
  ∀ σ : ResidueGalois U b, ∃ γ : Γ, ∀ z,
    e (residuePull b σ ((ordinary ℓ U m).obj K.obj) z) = ψ γ (e z)

/-- A single element for all perverse indices suffices for the direct sum. -/
theorem RealizesResiduePull.of_columns {G : Type v} [Group G] (φ : Γ →* G)
    (b : U) (K : Heart ℓ U) (m : ℤ) {D : ℤ → Type (u+1)}
    [∀ n, AddCommGroup (D n)] [∀ n, Module (PadicAlgCl ℓ) (D n)]
    (ρ : ∀ n, Representation (PadicAlgCl ℓ) G (D n))
    (e : (heartStalk ℓ b m).obj K ≃ₗ[PadicAlgCl ℓ] ⨁ n, D n)
    (h : ∀ σ : ResidueGalois U b, ∃ γ : Γ, ∀ n z,
      e (residuePull b σ ((ordinary ℓ U m).obj K.obj) z) n = ρ n (φ γ) (e z n)) :
    RealizesResiduePull b K m ((Representation.directSum ρ).comp φ) e := by
  intro σ
  obtain ⟨γ, hγ⟩ := h σ
  exact ⟨γ, fun z => DFinsupp.ext fun n => hγ n z⟩

/-- The same comparison commutes with perverse endomorphisms and
identifies the generic loop actions with operators of the representation. -/
theorem RealizesResiduePull.comparison [IsLocallyNoetherian U] [IrreducibleSpace U] [IsRegular U]
    {b : U} {K : Heart ℓ U} {m : ℤ} {ψ : Representation (PadicAlgCl ℓ) Γ V}
    {e : (heartStalk ℓ b m).obj K ≃ₗ[PadicAlgCl ℓ] V}
    (test : RealizesResiduePull b K m ψ e) (hb : IsGenericPoint b Set.univ)
    (M : LisseMonodromy ℓ U (U.residueField b)) (d : ℕ) (hm : m = -(d : ℤ))
    (hl : LisseCohomology ℓ K.obj) :
    ∃ p : StalkSpace (geometricPoint U b) (lisseOfPerverse d K hl) ≃ₗ[PadicAlgCl ℓ]
        (heartStalk ℓ b m).obj K,
      IsGenericStalkComparison K d hl b m p ∧
        CoversMonodromy M (geometricPoint U b) (lisseOfPerverse d K hl) ψ (p.trans e) := by
  subst m
  exact ⟨genericStalkEquiv K d hl b, genericStalkComparison K d hl b,
    CoversMonodromy.of_residuePull b hb M K d hl ψ e test⟩

variable {k : Type u} [Field k] {d : ℕ}

variable {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y]
    [IsLocallyNoetherian U] [CompactSpace U] [IrreducibleSpace U] [IsRegular U]
    [TopologicalSpace.NoetherianSpace U]
    {W : Type (u+1)} [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    {B : ℤ → Heart ℓ X} {x y : X} {n : ℤ}
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y n)]

/-- Construct the intermediate extension comparison from the action on
ordinary stalks and the common representatives of the cap operators. -/
theorem HasIntermediateCaps.of_residuePull (a : U ⟶ Spec (.of k))
    (hd : topologicalKrullDim U = (d : ℕ∞)) {j : U ⟶ Y} [IsOpenImmersion j]
    {h : PreservesHeart ℓ j} {I : Heart ℓ U ⥤ Heart ℓ Y} {R : Heart ℓ Y}
    (ext : IsIntermediateExtension (restrictHeart ℓ j h) I) (noB : NoBoundary (restrictHeart ℓ j h) R)
    (lisse : LisseCohomology ℓ ((restrictHeart ℓ j h).obj R).obj)
    {b : U} {c : Y} {r : ℤ}
    (e : (heartStalk ℓ b (n + r)).obj ((restrictHeart ℓ j h).obj R) ≃ₗ[PadicAlgCl ℓ]
      supportRow ℓ B y n)
    (s : ∀ m, (heartStalk ℓ c (m + r)).obj R ≃ₗ[PadicAlgCl ℓ] supportRow ℓ B x m)
    {ψ : Representation (PadicAlgCl ℓ) Γ (supportRow ℓ B y n)} {i : V →ₗ[PadicAlgCl ℓ] W}
    (hb : IsGenericPoint b Set.univ) (deg : n + r = -(d : ℤ))
    (test : RealizesResiduePull b ((restrictHeart ℓ j h).obj R) (n + r) ψ e)
    (caps : ∀ v : V, ∃ q : End R,
      (∀ z, e (((heartStalk ℓ b (n + r)).map ((restrictHeart ℓ j h).map q.asHom)).hom z) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) (i v) • e z) ∧
      ∀ m z, s m (((heartStalk ℓ c (m + r)).map q.asHom).hom z) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) v • s m z) : HasIntermediateCaps ℓ B x y n ψ i := by
  obtain ⟨p, cmp, cover⟩ := test.comparison hb (regularMonodromy ℓ U (U.residueField b)) d deg lisse
  exact HasIntermediateCaps.of_regular d a hd ext noB lisse e s cmp cover caps

end Langlands.Ngo.Nonstandard
