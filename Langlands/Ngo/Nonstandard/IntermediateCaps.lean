import Langlands.Ngo.Nonstandard.CapExtension
import Langlands.Ngo.Nonstandard.RowSpecialization
import Langlands.Geometry.Perverse.OpenIntermediate

/-! # A common intermediate extension for the specialized cap maps -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

universe u v w
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y U : Scheme.{u}}

/-- Ordinary stalk evaluation on the perverse heart. -/
abbrev heartStalk (ℓ : ℕ) [Fact ℓ.Prime] {Y : Scheme.{u}} (x : Y) (m : ℤ) :=
  (heart ℓ Y).ι ⋙ stalk ℓ Y x m

local instance heartStalkAdditive (x : Y) (m : ℤ) : (heartStalk ℓ x m).Additive where
  map_add := by
    intro K L f g
    exact (stalk ℓ Y x m).map_add (f := f.hom) (g := g.hom)

local instance restrictionAdditive [TopologicalSpace.NoetherianSpace Y]
    [TopologicalSpace.NoetherianSpace U] (j : U ⟶ Y) (h : PreservesHeart ℓ j) :
    (restrictHeart ℓ j h).Additive where
  map_add := by
    intro K L f g
    apply ObjectProperty.hom_ext
    have : (pull ℓ j).Additive := by unfold pull; infer_instance
    exact (pull ℓ j).map_add (f := f.hom) (g := g.hom)

variable {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    {B : ℤ → Heart ℓ X} {x y : X} {k : ℤ}
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y k)]
    {Γ : Type w} [Group Γ]

/-- One intermediate extension realizes the sum of the columns. Its
restriction realizes the local intertwiners at the generic point. Each
specializing cap is represented by a single endomorphism of the extension. -/
def HasIntermediateCaps (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}
    (B : ℤ → Heart ℓ X) (x y : X) (k : ℤ) {V W : Type (u+1)}
    [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y k)]
    {Γ : Type w} [Group Γ] (ψ : Representation (PadicAlgCl ℓ) Γ (supportRow ℓ B y k))
    (i : V →ₗ[PadicAlgCl ℓ] W) : Prop :=
  ∃ (Y U : Scheme.{u}) (_ : TopologicalSpace.NoetherianSpace Y)
    (_ : TopologicalSpace.NoetherianSpace U) (j : U ⟶ Y) (_ : IsOpenImmersion j)
    (h : PreservesHeart ℓ j) (I : Heart ℓ U ⥤ Heart ℓ Y) (K : Heart ℓ Y)
    (a : Y) (b : U) (d : ℤ)
    (e : (heartStalk ℓ b (k + d)).obj ((restrictHeart ℓ j h).obj K) ≃ₗ[PadicAlgCl ℓ]
      supportRow ℓ B y k)
    (s : ∀ m, (heartStalk ℓ a (m + d)).obj K ≃ₗ[PadicAlgCl ℓ] supportRow ℓ B x m),
    let J := restrictHeart ℓ j h
    IsIntermediateExtension J I ∧ NoBoundary J K ∧
    (∀ f : Representation.IntertwiningMap ψ ψ, ∃! t : End (J.obj K),
      ∀ z, e (((heartStalk ℓ b (k + d)).map t.asHom).hom z) = f (e z)) ∧
    ∀ v : V, ∃ c : End K,
      (∀ z, e (((heartStalk ℓ b (k + d)).map (J.map c.asHom)).hom z) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) (i v) • e z) ∧
      ∀ m z, s m (((heartStalk ℓ a (m + d)).map c.asHom).hom z) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) v • s m z

/-- Apply intermediate extension and evaluation to every ordinary degree. -/
theorem HasIntermediateCaps.transport
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y k)]
    {ψ : Representation (PadicAlgCl ℓ) Γ (supportRow ℓ B y k)} {i : V →ₗ[PadicAlgCl ℓ] W}
    (data : HasIntermediateCaps ℓ B x y k ψ i)
    (equiv : ∀ (v : V) g z, ψ g (ExteriorAlgebra.ι (PadicAlgCl ℓ) (i v) • z) =
      ExteriorAlgebra.ι (PadicAlgCl ℓ) (i v) • ψ g z) (m : ℤ) :
    HasCapTransport ψ i (supportRow ℓ B x m) := by
  obtain ⟨Y, U, _, _, j, _, h, I, K, a, b, d, e, s, ext, noB, full, caps⟩ := data
  refine HasCapTransport.of_intermediate ext K noB (heartStalk ℓ b (k + d))
    (heartStalk ℓ a (m + d)) e (s m) ψ i ?_ equiv ?_
  · intro f
    obtain ⟨t, ht, uniq⟩ := full f
    refine ⟨t, LinearMap.ext fun z => ?_, ?_⟩
    · rw [endEvaluation_apply, ht, e.apply_symm_apply]
      rfl
    · intro t' ht'
      apply uniq t'
      intro z
      have he := DFunLike.congr_fun ht' (e z)
      rw [endEvaluation_apply, e.symm_apply_apply] at he
      exact he
  · intro v
    obtain ⟨c, gen, spec⟩ := caps v
    refine ⟨c, fun z => ?_, fun z => ?_⟩
    · change e (((heartStalk ℓ b (k + d)).map ((restrictHeart ℓ j h).map c.asHom)).hom
        (e.symm z)) = _
      rw [gen, e.apply_symm_apply]
    · rw [endEvaluation_apply, spec, LinearEquiv.apply_symm_apply]

/-- A split Tate specialization and a common intermediate extension supply
the row comparison. Equivariance of the generic caps for the local group
follows by restricting the larger monodromy action to the fixed image. -/
theorem HasRowSpecialization.of_intermediate_tate {G : Type v} [Group G]
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y k)]
    (φ : Γ →* G) (τ : Representation (PadicAlgCl ℓ) G W)
    (ρ : ∀ n, Representation (PadicAlgCl ℓ) G (stalkSpace ℓ (B n).obj y k))
    (ss : ∀ n, Representation.IsSemisimpleRepresentation (ρ n))
    (eqv : ∀ g w (a : supportRow ℓ B y k),
      Representation.directSum ρ g (ExteriorAlgebra.ι (PadicAlgCl ℓ) w • a) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) (τ g w) • Representation.directSum ρ g a)
    {L M : Type*} [AddCommGroup L] [Module (PadicAlgCl ℓ) L]
    [AddCommGroup M] [Module (PadicAlgCl ℓ) M]
    {q : L →ₗ[PadicAlgCl ℓ] V} {r : M →ₗ[PadicAlgCl ℓ] W}
    {σ : L →ₗ[PadicAlgCl ℓ] M} {a : Γ → Module.End (PadicAlgCl ℓ) M}
    (tate : HasFixedSplitTateImage q r σ a) (desc : ∀ g z, r (a g z) = τ (φ g) (r z))
    (β : V →ₗ[PadicAlgCl ℓ] L) (lift : q.comp β = LinearMap.id)
    (data : HasIntermediateCaps ℓ B x y k ((Representation.directSum ρ).comp φ)
      ((r.comp σ).comp β)) : HasRowSpecialization.{u,v,w} ℓ B x y k V W := by
  refine HasRowSpecialization.of_tate φ τ ρ ss eqv tate desc β lift (data.transport ?_)
  have fixed := (tate.2.2 (τ.comp φ) desc β lift).2.1
  intro v g z
  exact (eqv (φ g) _ z).trans (congrArg
    (fun w => ExteriorAlgebra.ι (PadicAlgCl ℓ) w • Representation.directSum ρ (φ g) z)
    (fixed g v))

end Langlands.Ngo.Nonstandard
