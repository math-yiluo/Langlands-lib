import Langlands.Ngo.Nonstandard.ColumnGerm
import Langlands.Ngo.Nonstandard.ColumnSpecialization
import Langlands.Ngo.Nonstandard.TateCoordinates

/-! # Fixed isometries on the ambient Tate fibres -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry CommGroupScheme AbelianScheme

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {x y : X} {o t : Y}
    {T : Modules ℓ X} {Γ : Type u} [Group Γ]

/-- A specialization of germs with image fixed under a subgroup action
specified by a homomorphism to the residue Galois group. -/
def IsFixedTransport [TopologicalSpace.NoetherianSpace X] (φ : Γ →* ResidueGalois X y) (σ : fiber ℓ X x ⟶ fiber ℓ X y) : Prop :=
  (∃ f, TransportsGeometricGerms ℓ X y x f σ) ∧
    ∀ (M : Modules ℓ X) (τ : Γ) z, residueRepresentation y M (φ τ) (σ.app M z) = σ.app M z

section Pull
variable {g : Y ⟶ X}
    {θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y o}
    {θ' : fiber ℓ X y ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y t}
    {α : fiber ℓ Y o ⟶ fiber ℓ Y t}

/-- The two comparisons with ordinary cohomology cancel by naturality. -/
lemma capClassTransport_eq (H : Db ℓ X) :
    capClassTransport g H θ θ' α = ((ambientTransport g θ θ' α).app ((ordinary ℓ X (-1)).obj H)).hom := by
  let e := (leftDerivedUpperStarHomologyIso (Profinite.padicAlgClRingObj ℓ) g (-1)).app H.obj
  let M := (ordinary ℓ X (-1)).obj H
  ext z
  change θ'.inv.app M ((fiber ℓ Y t).map e.inv
    (α.app _ ((fiber ℓ Y o).map e.hom (θ.hom.app M z)))) = θ'.inv.app M (α.app _ (θ.hom.app M z))
  have eq := ConcreteCategory.congr_hom (α.naturality e.hom) (θ.hom.app M z)
  change α.app _ ((fiber ℓ Y o).map e.hom (θ.hom.app M z)) =
    (fiber ℓ Y t).map e.hom (α.app _ (θ.hom.app M z)) at eq
  rw [eq]
  exact congrArg (θ'.inv.app M) (Iso.inv_hom_id_apply ((fiber ℓ Y t).mapIso e).symm _)

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]

/-- Restrict residue automorphisms after specialization by sections. -/
theorem ComparesLifts.fixed (h : ComparesLifts g θ) (h' : ComparesLifts g θ')
    {φ : ResidueGalois Y t →* ResidueGalois X y} (hφ : RespectsResidue g θ' φ)
    {f : residueProEtalePoint Y t ⟶ residueProEtalePoint Y o}
    (hα : TransportsGeometricGerms ℓ Y t o f α)
    (fixed : ∀ (M : Modules ℓ Y) ρ, IsCondensedQbarGaloisAction ℓ Y t M ρ →
      ∀ τ z, ρ τ (α.app M z) = α.app M z) :
    IsFixedTransport φ (ambientTransport g θ θ' α) := by
  refine ⟨h.transport h' hα, ?_⟩
  intro M τ z
  let N := (upperStar (Profinite.padicAlgClRingObj ℓ) g).obj M
  let v := θ.hom.app M z
  let e := θ'.app M
  change residueRepresentation y M (φ τ) (e.inv (α.app N v)) = e.inv (α.app N v)
  apply (e.toLinearEquiv).injective
  change θ'.hom.app M (residueRepresentation y M (φ τ) (e.inv (α.app N v))) = θ'.hom.app M (e.inv (α.app N v))
  rw [hφ, show θ'.hom.app M (e.inv (α.app N v)) = α.app N v from
    ConcreteCategory.congr_hom (θ'.inv_hom_id_app M) _]
  exact fixed N _ (residueRepresentation_isAction t N) τ v

end Pull

/-- A geometric model for one quotient in the coordinates of the ambient pairing. -/
def IsTateCoordinate (b : CondensedQbarPairing ℓ X T) (d : ℕ) (x : X)
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    (q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K)
    (G : CommGroupScheme (Spec (.of K))) (A : AbelianScheme (Spec (.of K)))
    (a : G ⟶ A.toCommGroupScheme) (e : G.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T)
    (l : A.toCommGroupScheme.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] V)
    (U : LinearMap.BilinForm (PadicAlgCl ℓ) ((fiber ℓ X x).obj T)),
    (ℓ : K) ≠ 0 ∧ SmoothOfRelativeDimension d G.X.hom ∧ ConnectedSpace G.X.left ∧
    IsGeometricChevalleyQuotient G A a ∧ IsGeometricFiberPairing ℓ X T b x U ∧
    IsTatePolarizationAt ℓ A a (U.compl₁₂ e.toLinearMap e.toLinearMap) ∧
    q.comp e.toLinearMap = l.toLinearMap.comp (tateSpaceMap ℓ a)

variable {b : CondensedQbarPairing ℓ X T} {d : ℕ}
    {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    {q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V}
    {r : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] W}

theorem IsTateCoordinate.polarized (h : IsTateCoordinate b d x q)
    (hb : IsAlternatingCoefficientPairing ℓ X T b) : IsPolarizedResidueQuotient x q := by
  obtain ⟨_, _, _, _, _, _, e, l, _, hk, hd, hc, ha, hu, hp, eq⟩ := h
  have hq := (IsPolarizedResidueQuotient.of_chevalley hk hd hc ha hb hu e hp).map l
  have : q = (q.comp e.toLinearMap).comp e.symm.toLinearMap := by ext; simp
  rw [this, eq]
  exact hq

variable [TopologicalSpace.NoetherianSpace X] {φ : Γ →* ResidueGalois X y}
    {σ : fiber ℓ X x ⟶ fiber ℓ X y}

/-- The action on the generic geometric Tate quotient is restriction of the
ambient residue action. Every lift of the special quotient has fixed split image. -/
theorem IsFixedTransport.split (h : IsFixedTransport φ σ)
    (hb : IsAlternatingCoefficientPairing ℓ X T b)
    {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
    {G : CommGroupScheme (Spec (.of k))} {H : CommGroupScheme (Spec (.of K))}
    {A : AbelianScheme (Spec (.of k))} {a : G ⟶ A.toCommGroupScheme}
    {D : AbelianScheme (Spec (.of K))} {c : H ⟶ D.toCommGroupScheme}
    (e : G.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T)
    (e' : H.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X y).obj T)
    {U : LinearMap.BilinForm (PadicAlgCl ℓ) ((fiber ℓ X x).obj T)}
    {Z : LinearMap.BilinForm (PadicAlgCl ℓ) ((fiber ℓ X y).obj T)}
    (hk : (ℓ : k) ≠ 0) (hd : SmoothOfRelativeDimension d G.X.hom) (hc : ConnectedSpace G.X.left)
    (ha : IsGeometricChevalleyQuotient G A a) (hu : IsGeometricFiberPairing ℓ X T b x U)
    (hp : IsTatePolarizationAt ℓ A a (U.compl₁₂ e.toLinearMap e.toLinearMap))
    (hK : (ℓ : K) ≠ 0) (hd' : SmoothOfRelativeDimension d H.X.hom) (hc' : ConnectedSpace H.X.left)
    (hcq : IsGeometricChevalleyQuotient H D c) (hz : IsGeometricFiberPairing ℓ X T b y Z)
    (hp' : IsTatePolarizationAt ℓ D c (Z.compl₁₂ e'.toLinearMap e'.toLinearMap)) :
    HasFixedSplitTateImage (tateSpaceMap ℓ a) (tateSpaceMap ℓ c)
      (e'.symm.toLinearMap.comp ((σ.app T).hom.comp e.toLinearMap))
      (fun g => e'.symm.conj (residueRepresentation y T (φ g))) := by
  obtain ⟨⟨f, hf⟩, fixed⟩ := h
  let π := (residueRepresentation y T).comp φ
  let ρ := tateConjugate e'.symm π
  let S := e'.symm.toLinearMap.comp ((σ.app T).hom.comp e.toLinearMap)
  let η := Z.compl₁₂ e'.toLinearMap e'.toLinearMap
  have hS (v w) : η (S v) (S w) = (U.compl₁₂ e.toLinearMap e.toLinearMap) v w := by
    change Z (e' (e'.symm (σ.app T (e v)))) (e' (e'.symm (σ.app T (e w)))) = U (e v) (e w)
    rw [e'.apply_symm_apply, e'.apply_symm_apply]
    exact (condensedQbarPairing ℓ X T b hb).2.2 y x f σ hf Z U hz hu (e v) (e w)
  have hρ (g v w) : η (ρ g v) (ρ g w) = η v w := by
    change Z (e' (e'.symm (residueRepresentation y T (φ g) (e' v))))
      (e' (e'.symm (residueRepresentation y T (φ g) (e' w)))) = Z (e' v) (e' w)
    rw [e'.apply_symm_apply, e'.apply_symm_apply]
    exact ((condensedQbarGalois ℓ).1 X y).2.2 T b hb Z _ hz (residueRepresentation_isAction y T)
      (φ g) (e' v) (e' w)
  have fix (g v) : ρ g (S v) = S v := by
    change e'.symm (residueRepresentation y T (φ g) (e' (e'.symm (σ.app T (e v))))) =
      e'.symm (σ.app T (e v))
    rw [e'.apply_symm_apply, fixed]
  have pol := IsPolarizedResidueQuotient.of_chevalley hK hd' hc' hcq hb hz e' hp'
  have desc (g v) : tateSpaceMap ℓ c (ρ g v) = pol.rep (φ g) (tateSpaceMap ℓ c v) := by
    have eq := pol.desc (φ g) (e' v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e'.symm_apply_apply] at eq
    exact eq
  obtain ⟨n, hn⟩ := exists_hasRelativeDimension_of_field A
  obtain ⟨_, _, _, spl, _⟩ := geometricChevalleyTate k ℓ hk G d hd hc A n hn a ha
  refine ⟨spl, ⟨pol.rep.comp φ, desc, ?_⟩, ?_⟩
  · intro τ hτ
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := pol.1 z
    exact (hτ g (e'.symm v)).symm.trans (desc g (e'.symm v))
  · intro τ hτ β hβ i
    obtain ⟨hi, P, hP, stable⟩ := (geometricTateSpecialization.{u,u} k K ℓ hk hK G H d hd hc hd' hc'
      A a D c ha hcq _ _ hp hp' S hS).2 β hβ
    refine ⟨hi, ?_, P, hP, stable Γ ρ τ hρ hτ fix⟩
    intro g v
    change τ g (tateSpaceMap ℓ c (S (β v))) = tateSpaceMap ℓ c (S (β v))
    exact (hτ g _).symm.trans (congrArg (tateSpaceMap ℓ c) (fix g (β v)))

/-- The local cap criterion uses just the two ambient coordinates once
the transport has fixed image for the restricted group. -/
theorem HasLocalTateCaps.of_ambient {B : ℤ → Heart ℓ X} {m : ℤ}
    [∀ n, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x n)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)]
    (hb : IsAlternatingCoefficientPairing ℓ X T b) (hq : IsTateCoordinate b d x q)
    (hr : IsTateCoordinate b d y r) (h : IsFixedTransport φ σ)
    (caps : ∃ β : V →ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T, q.comp β = LinearMap.id ∧
      HasIntermediateCaps ℓ B x y m ((rowResidueRepresentation y m B).comp φ)
        ((r.comp (σ.app T).hom).comp β)) : HasLocalTateCaps.{u,u} B x y m q r := by
  obtain ⟨_, _, _, _, _, _, e, l, _, hk, hd, hc, ha, hu, hp, eq⟩ := hq
  obtain ⟨_, _, _, _, _, _, e', l', _, hK, hd', hc', hcq, hz, hp', eq'⟩ := hr
  obtain ⟨β, hβ, cap⟩ := caps
  exact HasLocalTateCaps.of_coordinates φ (σ.app T).hom ((residueRepresentation y T).comp φ) e e'
    (.refl _ _) (.refl _ _) l l'
    (h.split hb e e' hk hd hc ha hu hp hK hd' hc' hcq hz hp') eq eq' (fun _ _ => rfl) β hβ cap

end Langlands.Ngo.Nonstandard
