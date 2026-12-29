import Langlands.Ngo.Nonstandard.ColumnSpecialization
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence

/-! # Generic endomorphisms of local perverse columns -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {Y : Scheme.{u}}

private def columnPullId (ℓ : ℕ) [Fact ℓ.Prime] (Y : Scheme.{u}) :
    pull ℓ (𝟙 Y) ≅ 𝟭 (Db ℓ Y) :=
  let J := (boundedConstructible (coeff ℓ Y)).ι
  ((Functor.whiskeringRight (Db ℓ Y) _ _).obj J).preimageIso
    (Functor.isoWhiskerLeft J (leftDerivedUpperStarId (Profinite.padicAlgClRingObj ℓ) Y))

private theorem columnPreservesId (ℓ : ℕ) [Fact ℓ.Prime] (Y : Scheme.{u}) :
    PreservesHeart ℓ (𝟙 Y) := by
  intro K
  let i := (columnPullId ℓ Y).app K.obj
  constructor
  · intro x m hm
    exact K.property.1 x m fun hz => hm (hz.of_iso ((stalk ℓ Y x m).mapIso i))
  · intro A h f
    apply (cancel_mono i.hom).mp
    rw [zero_comp]
    exact K.property.2 A h (f ≫ i.hom)

private def columnRestrictId (ℓ : ℕ) [Fact ℓ.Prime] (Y : Scheme.{u}) :
    restrictHeart ℓ (𝟙 Y) (columnPreservesId ℓ Y) ≅ 𝟭 (Heart ℓ Y) :=
  let J := (heart ℓ Y).ι
  ((Functor.whiskeringRight (Heart ℓ Y) _ _).obj J).preimageIso
    (Functor.isoWhiskerLeft J (columnPullId ℓ Y))

private theorem columnExtensionId {C : Type*} [Category* C] [HasZeroMorphisms C]
    {J : C ⥤ C} (e : J ≅ 𝟭 C) : IsIntermediateExtension J (𝟭 C) := by
  have nb (X : C) : NoBoundary J X := by
    intro Z hz
    have z : IsZero Z := hz.of_iso (e.app Z).symm
    exact ⟨fun _ => z.eq_of_src _ _, fun _ => z.eq_of_tgt _ _⟩
  refine ⟨⟨e⟩, inferInstance, inferInstance, nb, fun X _ => ⟨(e.app X).symm⟩, fun _ h => h, ?_⟩
  intro X
  have eq : Simple (J.obj X) ↔ Simple X := Simple.iff_of_iso (e.app X)
  exact ⟨fun h => ⟨nb X, eq.mpr h.1⟩, fun h => ⟨eq.mp h.2, @Simple.not_isZero _ _ _ _ h.2⟩⟩

variable [TopologicalSpace.NoetherianSpace Y]

/-- Full faithfulness on endomorphisms at a single geometric point in the
specified ordinary degree. The degree is measured on the whole local scheme. -/
def HasGenericEndomorphisms (R : Heart ℓ Y) (t : Y) (m : ℤ) : Prop :=
  let G := heartStalk ℓ t m
  let ρ := heartResidueRepresentation t m R
  ∀ f : Module.End (PadicAlgCl ℓ) (G.obj R), (∀ σ z, f (ρ σ z) = ρ σ (f z)) →
    ∃! u : End R, ∀ z, (G.map u.asHom).hom z = f z

variable {Γ : Type w} [Group Γ] {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]

theorem HasGenericEndomorphisms.lift {R : Heart ℓ Y} {t : Y} {m : ℤ}
    (full : HasGenericEndomorphisms R t m)
    {ψ : Representation (PadicAlgCl ℓ) Γ V}
    {e : (heartStalk ℓ t m).obj R ≃ₗ[PadicAlgCl ℓ] V} (test : RealizesResiduePull t R m ψ e)
    (f : Representation.IntertwiningMap ψ ψ) :
    ∃! u : End R, ∀ z, e (((heartStalk ℓ t m).map u.asHom).hom z) = f (e z) := by
  let F := e.symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ e.toLinearMap
  have val (z) : e (F z) = f (e z) := e.apply_symm_apply _
  have comm (σ : ResidueGalois Y t) (z) :
      F (heartResidueRepresentation t m R σ z) = heartResidueRepresentation t m R σ (F z) := by
    obtain ⟨γ, hγ⟩ := test σ
    have eq (a) : e (heartResidueRepresentation t m R σ a) = ψ γ (e a) :=
      (congrArg e (residueRepresentation_apply t ((ordinary ℓ Y m).obj R.obj) σ a)).trans (hγ a)
    apply e.injective
    rw [val, eq, eq, val]
    exact DFunLike.congr_fun (f.isIntertwining' γ) (e z)
  obtain ⟨u, hu, uniq⟩ := full F comm
  exact ⟨u, fun z => (congrArg e (hu z)).trans (val z),
    fun b hb => uniq b fun z => e.injective ((hb z).trans (val z).symm)⟩

/-- The intermediate comparison can be realized on the entire local scheme
when the ordinary generic stalk lifts residue-equivariant endomorphisms. -/
theorem HasIntermediateCaps.of_generic {X : Scheme.{u}} {B : ℤ → Heart ℓ X} {x y : X} {k : ℤ}
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y k)]
    {ψ : Representation (PadicAlgCl ℓ) Γ (supportRow ℓ B y k)} {i : V →ₗ[PadicAlgCl ℓ] W}
    {R : Heart ℓ Y} {t o : Y} {n : ℤ}
    (e : (heartStalk ℓ t (k + n)).obj R ≃ₗ[PadicAlgCl ℓ] supportRow ℓ B y k)
    (s : ∀ m, (heartStalk ℓ o (m + n)).obj R ≃ₗ[PadicAlgCl ℓ] supportRow ℓ B x m)
    (full : HasGenericEndomorphisms R t (k + n)) (test : RealizesResiduePull t R (k + n) ψ e)
    (caps : ∀ v : V, ∃ u : End R,
      (∀ z, e (((heartStalk ℓ t (k + n)).map u.asHom).hom z) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) (i v) • e z) ∧
      ∀ m z, s m (((heartStalk ℓ o (m + n)).map u.asHom).hom z) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) v • s m z) : HasIntermediateCaps ℓ B x y k ψ i := by
  let J := restrictHeart ℓ (𝟙 Y) (columnPreservesId ℓ Y)
  let G := heartStalk ℓ t (k + n)
  let δ : J ≅ 𝟭 _ := columnRestrictId ℓ Y
  let a := (G.mapIso (δ.app R)).toLinearEquiv
  have ext := columnExtensionId δ
  have nb : NoBoundary J R := ext.2.2.2.1 R
  have bij := intermediate_mapEnd_bijective ext R nb
  have eq (u : End R) (z : G.obj (J.obj R)) :
      a ((G.map (J.map u.asHom)).hom z) = (G.map u.asHom).hom (a z) := by
    have h := congrArg G.map (δ.hom.naturality u.asHom)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact congrArg (fun f => ModuleCat.Hom.hom f z) h
  refine ⟨Y, Y, inferInstance, inferInstance, 𝟙 Y, inferInstance, columnPreservesId ℓ Y, 𝟭 _,
    R, o, t, n, a.trans e, s, ext, nb, ?_, ?_⟩
  · intro f
    obtain ⟨u, hu, uniq⟩ := full.lift test f
    refine ⟨J.mapEnd R u, fun z => (congrArg e (eq u z)).trans (hu _), ?_⟩
    intro v hv
    obtain ⟨w, rfl⟩ := bij.2 v
    apply congrArg (J.mapEnd R)
    apply uniq w
    intro z
    obtain ⟨z, rfl⟩ := a.surjective z
    exact (congrArg e (eq w z)).symm.trans (hv z)
  · intro v
    obtain ⟨u, hu, hs⟩ := caps v
    exact ⟨u, fun z => (congrArg e (eq u z)).trans (hu _), hs⟩

end Langlands.Ngo.Nonstandard
