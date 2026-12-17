import Langlands.Ngo.Endoscopy.Unramified
import Langlands.AlgebraicGeometry.FiniteEtale.StrictLocalPath
import Langlands.FieldTheory.ClosureTransport

/-! Comparison of finite étale fibres at the separable and algebraic closures. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Unramified

open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard

universe u

section Extension

variable {S : Scheme.{u}} {F Ω : Type u} [Field F] [IsSepClosed F] [Field Ω]
  (s : Spec (.of F) ⟶ S) (v : Spec (.of Ω) ⟶ Spec (.of F))
  (x : Spec (.of Ω) ⟶ S) (h : x = v ≫ s)

private theorem residue_sepClosed (L : Type u) [Field L] [IsSepClosed L] :
    IsSepClosed (IsLocalRing.ResidueField L) :=
  Langlands.FieldTheory.isSepClosed_of_ringEquiv
    (RingEquiv.ofBijective (IsLocalRing.residue L)
      ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩)

/-- Extension of a separably closed point induces a bijection on each finite étale fibre. -/
def extensionFiberEquiv (Y : Cover S) : Fiber s Y ≃ Fiber x Y := by
  letI := residue_sepClosed F
  subst x
  exact strictLocalSectionFiberEquiv F s v Y

theorem extensionFiberEquiv_left (Y : Cover S) (a : Fiber s Y) :
    (extensionFiberEquiv s v x h Y a).left = v ≫ a.left := by
  subst x
  rfl

variable [IsAlgClosed Ω]

include h in
theorem extensionFiberFinite (Y : Cover S) : Finite (Fiber s Y) := by
  have := geometricFiberFinite x Y
  exact Finite.of_equiv (Fiber x Y) (extensionFiberEquiv s v x h Y).symm

/-- Extension acts by the same precomposition on every cover, naturally in the cover. -/
def extensionPath :
    fiberFunctor s (extensionFiberFinite s v x h) ≅ fiberFunctor x (geometricFiberFinite x) :=
  NatIso.ofComponents (fun Y => FintypeCat.equivEquivIso (extensionFiberEquiv s v x h Y)) (by
    intro Y Z f
    ext a
    change Fiber s Y at a
    change extensionFiberEquiv s v x h Z (a ≫ f.hom) =
      extensionFiberEquiv s v x h Y a ≫ f.hom
    apply Over.OverMorphism.ext
    simp only [extensionFiberEquiv_left, Over.comp_left, Category.assoc])

theorem extensionPath_left (Y : Cover S) (a : Fiber s Y) :
    ((extensionPath s v x h).hom.app Y a).left = v ≫ a.left :=
  extensionFiberEquiv_left s v x h Y a

end Extension

open scoped PreGaloisCategory

private theorem conjugation_smul {S : Scheme.{u}} {A B : Cover S ⥤ FintypeCat.{u}}
    (e : A ≅ B) (γ : Aut A) (Y : Cover S) (a : A.obj Y) :
    e.hom.app Y (γ • a) = Aut.autMulEquivOfIso e γ • e.hom.app Y a := by
  change e.hom.app Y (γ.asIso.hom.app Y a) =
    e.hom.app Y (γ.asIso.hom.app Y (e.inv.app Y (e.hom.app Y a)))
  have ha := ConcreteCategory.congr_hom (e.hom_inv_id_app Y) a
  change e.inv.app Y (e.hom.app Y a) = a at ha
  rw [ha]

private theorem continuous_conjugation {S : Scheme.{u}} {A B : Cover S ⥤ FintypeCat.{u}}
    (e : A ≅ B) : Continuous (Aut.autMulEquivOfIso e) := by
  rw [Topology.IsInducing.continuous_iff
    (PreGaloisCategory.autEmbedding_isClosedEmbedding _).isInducing, continuous_pi_iff]
  intro Y
  have key : (fun σ => PreGaloisCategory.autEmbedding B (Aut.autMulEquivOfIso e σ) Y) =
      (fun τ : Aut (A.obj Y) => Aut.of ((e.app Y).symm ≪≫ τ.asIso ≪≫ e.app Y)) ∘
      (fun p => p Y) ∘ PreGaloisCategory.autEmbedding A := by
    funext σ
    apply Aut.ext
    apply Iso.ext
    rfl
  simp only [Function.comp_apply]
  rw [key]
  exact continuous_of_discreteTopology.comp ((continuous_apply _).comp continuous_induced_dom)

section Extension

variable {S : Scheme.{u}} {F Ω : Type u} [Field F] [IsSepClosed F] [Field Ω] [IsAlgClosed Ω]
  (s : Spec (.of F) ⟶ S) (v : Spec (.of Ω) ⟶ Spec (.of F))
  (x : Spec (.of Ω) ⟶ S) (h : x = v ≫ s)

/-- Conjugation by extension of fibres, with continuity in both directions. -/
def extensionPiEquiv :
    FundamentalGroup s (extensionFiberFinite s v x h) ≃ₜ* endoscopicPiOne x where
  toMulEquiv := Aut.autMulEquivOfIso (extensionPath s v x h)
  continuous_toFun := continuous_conjugation (extensionPath s v x h)
  continuous_invFun := continuous_conjugation (extensionPath s v x h).symm

theorem extensionPath_smul (γ : FundamentalGroup s (extensionFiberFinite s v x h))
    (Y : Cover S) (a : Fiber s Y) :
    (extensionPath s v x h).hom.app Y (γ • a) =
      extensionPiEquiv s v x h γ • (extensionPath s v x h).hom.app Y a :=
  conjugation_smul (extensionPath s v x h) γ Y a

/-- Restriction to covers pulled back along `f` commutes with change of field. -/
theorem extensionPiEquiv_map {T : Scheme.{u}} (f : T ⟶ S)
    (s' : Spec (.of F) ⟶ T) (x' : Spec (.of Ω) ⟶ T) (h' : x' = v ≫ s')
    (hs : s' ≫ f = s) (hx : x' ≫ f = x)
    (γ : FundamentalGroup s' (extensionFiberFinite s' v x' h')) :
    extensionPiEquiv s v x h (fundamentalGroupMap f s' s hs _ _ γ) =
      fundamentalGroupMap f x' x hx _ _ (extensionPiEquiv s' v x' h' γ) := by
  apply fundamentalGroup_ext
  intro Y y
  obtain ⟨a, rfl⟩ := (extensionFiberEquiv s v x h Y).surjective y
  change _ • (extensionPath s v x h).hom.app Y a =
    _ • (extensionPath s v x h).hom.app Y a
  refine (extensionPath_smul s v x h _ Y a).symm.trans ?_
  apply Over.OverMorphism.ext
  erw [extensionPath_left, fundamentalGroupMap_smul_left]
  let b := pullbackFiberEquiv f s' s hs Y a
  erw [fundamentalGroupMap_smul_left_of_comp f x' x hx _ _ _ _
      ((extensionPath s' v x' h').hom.app ((pullbackFunctor f).obj Y) b)
      (Limits.pullback.fst Y.obj.hom f) Limits.pullback.condition (by
        erw [extensionPath_left, extensionPath_left, Category.assoc]
        exact congrArg (v ≫ ·) (pullbackFiberEquiv_apply_left_fst f s' s hs Y a)),
    ← extensionPath_smul, extensionPath_left, Category.assoc]

end Extension

section Transport

universe t
variable {Γ Δ : Type t} [Group Γ] [Group Δ] [TopologicalSpace Γ] [TopologicalSpace Δ]
  {D : BasedDatum.{u,u,u}}

private theorem datum_mk_eq {σ : Γ →* basedAutomorphisms D.datum D.base}
    {κ : DualTorus D} {b : (kappaRootDatum D κ).Base} {p : IsKappaBase D κ b}
    {ρ τ : Γ →* KappaPi0 D κ b} {hρ hτ oρ oτ} (h : ρ = τ) :
    (⟨κ,b,p,ρ,hρ,oρ⟩ : PointedDatum D σ) = ⟨κ,b,p,τ,hτ,oτ⟩ := by
  cases h
  rfl

/-- Changing the fundamental group by a continuous isomorphism preserves the entire lift. -/
def pointedEquiv (e : Δ ≃ₜ* Γ) (σ : Γ →* basedAutomorphisms D.datum D.base) :
    PointedDatum D σ ≃ PointedDatum D (σ.comp e.toMulEquiv.toMonoidHom) where
  toFun d := d.restrict e.toMulEquiv.toMonoidHom e.continuous
  invFun d :=
    { κ := d.κ
      b := d.b
      positive := d.positive
      ρκ := d.ρκ.comp e.symm.toMulEquiv.toMonoidHom
      locallyConstant := d.locallyConstant.comp_continuous e.symm.continuous
      overG := by
        ext γ : 1
        exact (DFunLike.congr_fun d.overG (e.symm γ)).trans (congrArg σ (e.apply_symm_apply γ)) }
  left_inv d := by
    rcases d with ⟨κ,b,p,ρ,hρ,oρ⟩
    apply datum_mk_eq
    ext γ : 1
    exact congrArg ρ (e.apply_symm_apply γ)
  right_inv d := by
    rcases d with ⟨κ,b,p,ρ,hρ,oρ⟩
    apply datum_mk_eq
    ext δ : 1
    exact congrArg ρ (e.symm_apply_apply δ)

end Transport

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]

/-- The finite fibre at the separable closure in the local setting. -/
theorem separableFiberFinite (Y : Cover (Spec (.of R))) : Finite (Fiber (separablePoint R K) Y) :=
  extensionFiberFinite _ _ _ (point_eq R K) Y

/-- The comparison at the geometric generic point. -/
abbrev separablePath :
    fiberFunctor (separablePoint R K) (separableFiberFinite R K) ≅
      fiberFunctor (point R K) (geometricFiberFinite _) :=
  extensionPath _ _ _ (point_eq R K)

abbrev separablePiOne := FundamentalGroup (separablePoint R K) (separableFiberFinite R K)

/-- Identification with the fundamental group used for the integral models. -/
abbrev separablePiEquiv : separablePiOne R K ≃ₜ* endoscopicPiOne (point R K) :=
  extensionPiEquiv _ _ _ (point_eq R K)

/-- Pointed endoscopic data in the two conventions for the generic point. -/
def separableDatumEquiv {D : BasedDatum.{u,u,u}}
    (σ : endoscopicPiOne (point R K) →* basedAutomorphisms D.datum D.base) :
    SchemePointedDatum (point R K) D σ ≃
      PointedDatum D (σ.comp (separablePiEquiv R K).toMulEquiv.toMonoidHom) :=
  pointedEquiv (D := D) (separablePiEquiv R K) σ

end Langlands.Ngo.Unramified
