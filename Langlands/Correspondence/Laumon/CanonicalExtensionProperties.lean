import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.GmEndMonodromy
import Langlands.Sheaf.LisseStalkDetection
import Langlands.Sheaf.LisseTensorMonodromy
import Langlands.Correspondence.HenniartLadicTensor
import Langlands.Correspondence.Laumon.GmConstantSheaves
import Langlands.Correspondence.Laumon.FieldMonodromyLadic
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut

/-!
# Properties of the canonical extension along a retraction

The properties of the canonical extension along a continuous homomorphism
`r : π₁(𝔾_m) → Gal(Ω/K)`, each under the property of `r` it uses: local monodromy, tameness at
the opposite end, speciality, uniqueness, finite geometric monodromy, functoriality, exactness,
tensor products and constant twists (Laumon 1987, Théorème (2.2.2.2), p. 157; Katz 1986,
(1.5.3)–(1.5.7), pp. 84–86).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Langlands.Henniart.LocalNumerical

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] (e : FourierEnd)
  (r : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e)) →* Gal(endGenericClosure k/endField k))
  (hr : Continuous r)

local notation "E" => PadicAlgCl ℓ

/-- The local monodromy at `e` of the canonical extension along a retraction `r` of the local
monodromy map is isomorphic to `V`. -/
theorem canonicalExtension_localMonodromy (hloc : ∀ σ, r (gmLocalMonodromy k e σ) = σ)
    (V : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k))
    (hV : IsLadicContinuous ℓ V) :
    Nonempty (FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        ((canonicalExtension k ℓ e r hr V hV).upperStar ℓ (puncturedEndToGm k e))) V) :=
  ⟨localMonodromyEquivOfStalkEquiv k ℓ e _ r hloc (canonicalExtensionStalkEquiv k ℓ e r hr V hV)
    (canonicalExtensionStalkEquiv_monodromy k ℓ e r hr V hV)⟩

/-- An element of the kernel of `r` acts trivially on the stalk of the canonical extension
along `r`. -/
theorem canonicalExtension_monodromy_of_mem_ker
    (V : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k))
    (hV : IsLadicContinuous ℓ V) {g : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e))}
    (hg : g ∈ r.ker) (v) :
    gmMonodromy k ℓ e (canonicalExtension k ℓ e r hr V hV) g v = v :=
  (canonicalExtensionStalkEquiv k ℓ e r hr V hV).injective
    ((canonicalExtensionStalkEquiv_monodromy k ℓ e r hr V hV g v).trans
      ((congrArg (fun τ => V.representation τ (canonicalExtensionStalkEquiv k ℓ e r hr V hV v))
        (MonoidHom.mem_ker.mp hg)).trans
        (LinearMap.congr_fun (map_one V.representation) _)))

/-- The canonical extension along `r` is tame at the opposite end if `r` is trivial on the kernel
of the quotient classifying the covers tame at the opposite end. -/
theorem canonicalExtension_isTameLisseAt
    (htame : coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite) ≤ r.ker)
    (V : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k))
    (hV : IsLadicContinuous ℓ V) :
    IsTameLisseAt k ℓ e.opposite (canonicalExtension k ℓ e r hr V hV) :=
  isTameLisseAt_opposite_of_coverKernel k ℓ e _ fun _ hg v =>
    canonicalExtension_monodromy_of_mem_ker k ℓ e r hr V hV (htame hg) v

/-- The canonical extension along `r` is special if the special cover kernel is contained in the
kernel of `r`. -/
theorem canonicalExtension_special
    (hker : coverKernel (gmEndPoint k e) (specialCover k e) ≤ r.ker)
    (V : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k))
    (hV : IsLadicContinuous ℓ V) :
    ∀ g ∈ coverKernel (gmEndPoint k e) (specialCover k e), ∀ v,
      gmMonodromy k ℓ e (canonicalExtension k ℓ e r hr V hV) g v = v :=
  fun _ hg v => canonicalExtension_monodromy_of_mem_ker k ℓ e r hr V hV (hker hg) v

/-- If the inertia group acts on `V` through a finite quotient and `r` maps the geometric
fundamental group into the inertia group, the geometric fundamental group acts on the stalk of
the canonical extension through a finite quotient. -/
theorem canonicalExtension_finite_geometric
    (hgeo : ∀ g ∈ gmGeometricSubgroup k (gmEndPoint k e),
      r g ∈ (endUnramifiedField k).fixingSubgroup)
    (V : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k))
    (hV : IsLadicContinuous ℓ V)
    (hfin : (Set.range fun σ : (endUnramifiedField k).fixingSubgroup =>
      V.representation (σ : Gal(endGenericClosure k/endField k))).Finite) :
    (Set.range fun g : gmGeometricSubgroup k (gmEndPoint k e) =>
      gmMonodromy k ℓ e (canonicalExtension k ℓ e r hr V hV)
        (g : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e)))).Finite := by
  refine (hfin.image fun A => (canonicalExtensionStalkEquiv k ℓ e r hr V hV).symm.toLinearMap ∘ₗ
    A ∘ₗ (canonicalExtensionStalkEquiv k ℓ e r hr V hV).toLinearMap).subset ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨V.representation (r g), ⟨⟨r g, hgeo g g.2⟩, rfl⟩, LinearMap.ext fun v => ?_⟩
  exact (canonicalExtensionStalkEquiv_symm_monodromy k ℓ e r hr V hV g _).trans
    (congrArg (gmMonodromy k ℓ e (canonicalExtension k ℓ e r hr V hV) g)
      ((canonicalExtensionStalkEquiv k ℓ e r hr V hV).symm_apply_apply v))

/-- **Uniqueness.** If the kernel of `r` is contained in the special cover kernel, every special
lisse sheaf on `𝔾_m` whose local monodromy at `e` is isomorphic to `V` is isomorphic to the
canonical extension of `V` along `r`. -/
theorem nonempty_iso_canonicalExtension (hloc : ∀ σ, r (gmLocalMonodromy k e σ) = σ)
    (hker : r.ker ≤ coverKernel (gmEndPoint k e) (specialCover k e))
    (V : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k))
    (hV : IsLadicContinuous ℓ V) (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (hF : ∀ g ∈ coverKernel (gmEndPoint k e) (specialCover k e), ∀ v, gmMonodromy k ℓ e F g v = v)
    (hFV : Nonempty (FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        (F.upperStar ℓ (puncturedEndToGm k e))) V)) :
    Nonempty (F ≅ canonicalExtension k ℓ e r hr V hV) := by
  obtain ⟨ψ⟩ := hFV
  obtain ⟨θ, hθ⟩ := stalkEquiv_of_localMonodromyEquiv k ℓ e F
    (ψ : (fieldMonodromy ℓ (endField k) (endGenericClosure k)
      (F.upperStar ℓ (puncturedEndToGm k e))).Equiv V.representation)
  have hloc' : ∀ g v, gmMonodromy k ℓ e F (gmLocalMonodromy k e (r g)) v =
      gmMonodromy k ℓ e F g v := fun g v => by
    have hmem : g⁻¹ * gmLocalMonodromy k e (r g) ∈
        coverKernel (gmEndPoint k e) (specialCover k e) :=
      hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, hloc, inv_mul_cancel])
    exact (congrArg (fun x => gmMonodromy k ℓ e F x v) (mul_inv_cancel_left g _).symm).trans
      ((LinearMap.congr_fun (map_mul (gmMonodromy k ℓ e F) g _) v).trans
        (congrArg (gmMonodromy k ℓ e F g) (hF _ hmem v)))
  have hθ' : ∀ g v, θ (gmMonodromy k ℓ e F g v) = V.representation (r g) (θ v) := fun g v =>
    (congrArg θ (hloc' g v)).symm.trans (hθ (r g) v)
  exact ProEtale.LisseMonodromy.IsEquivalenceAt.nonempty_iso_of_stalkEquiv
    (ProEtale.universalLisseMonodromy_isEquivalenceAt ℓ (gmOpen k) (endGenericClosure k)
      (gmEndPoint k e))
    (θ.trans (canonicalExtensionStalkEquiv k ℓ e r hr V hV).symm) fun g v =>
      (congrArg (canonicalExtensionStalkEquiv k ℓ e r hr V hV).symm (hθ' g v)).trans
        (canonicalExtensionStalkEquiv_symm_monodromy k ℓ e r hr V hV g (θ v))

/-- The stalk map of `canonicalExtensionMap` is the intertwiner under the stalk
identifications. -/
theorem gmStalkMap_canonicalExtensionMap
    {V W : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k)}
    (hV : IsLadicContinuous ℓ V) (hW : IsLadicContinuous ℓ W)
    (f : V.representation.IntertwiningMap W.representation) :
    gmStalkMap k ℓ e (canonicalExtensionMap k ℓ e r hr hV hW f) =
      (canonicalExtensionStalkEquiv k ℓ e r hr W hW).symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ
        (canonicalExtensionStalkEquiv k ℓ e r hr V hV).toLinearMap := by
  unfold canonicalExtensionMap gmStalkMap
  exact Exists.choose_spec (p := fun φ => ModuleCat.Hom.hom ((WeilCoefficients.toModuleCat ℓ).map
    ((ProEtale.lisseStalk ℓ (gmEndPoint k e)).map φ)) = _) _

/-- **Functoriality.** Under the stalk identifications, the stalk map of
`canonicalExtensionMap` is `f`. -/
theorem canonicalExtensionStalkEquiv_gmStalkMap
    {V W : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k)}
    (hV : IsLadicContinuous ℓ V) (hW : IsLadicContinuous ℓ W)
    (f : V.representation.IntertwiningMap W.representation) (v) :
    canonicalExtensionStalkEquiv k ℓ e r hr W hW
        (gmStalkMap k ℓ e (canonicalExtensionMap k ℓ e r hr hV hW f) v) =
      f (canonicalExtensionStalkEquiv k ℓ e r hr V hV v) :=
  (congrArg (canonicalExtensionStalkEquiv k ℓ e r hr W hW)
    (LinearMap.congr_fun (gmStalkMap_canonicalExtensionMap k ℓ e r hr hV hW f) v)).trans
    ((canonicalExtensionStalkEquiv k ℓ e r hr W hW).apply_symm_apply _)

/-- **Uniqueness of the map on intertwiners.** A morphism of canonical extensions whose stalk map
is `f` under the stalk identifications is `canonicalExtensionMap`. -/
theorem eq_canonicalExtensionMap
    {V W : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k)}
    (hV : IsLadicContinuous ℓ V) (hW : IsLadicContinuous ℓ W)
    (f : V.representation.IntertwiningMap W.representation)
    (φ : canonicalExtension k ℓ e r hr V hV ⟶ canonicalExtension k ℓ e r hr W hW)
    (hφ : ∀ v, canonicalExtensionStalkEquiv k ℓ e r hr W hW (gmStalkMap k ℓ e φ v) =
      f (canonicalExtensionStalkEquiv k ℓ e r hr V hV v)) :
    φ = canonicalExtensionMap k ℓ e r hr hV hW f :=
  (ProEtale.universalLisseMonodromy_isEquivalenceAt ℓ (gmOpen k) (endGenericClosure k)
    (gmEndPoint k e)).ext_of_lisseStalkMap (LinearMap.ext fun v =>
      (canonicalExtensionStalkEquiv k ℓ e r hr W hW).injective
        ((hφ v).trans (canonicalExtensionStalkEquiv_gmStalkMap k ℓ e r hr hV hW f v).symm))

/-- **Exactness.** The canonical extension carries a short exact sequence of representations to a
short exact sequence of sheaves. -/
theorem canonicalExtensionMap_shortExact
    {V₁ V₂ V₃ : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k)}
    (h₁ : IsLadicContinuous ℓ V₁) (h₂ : IsLadicContinuous ℓ V₂) (h₃ : IsLadicContinuous ℓ V₃)
    (f : V₁.representation.IntertwiningMap V₂.representation)
    (g : V₂.representation.IntertwiningMap V₃.representation)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) :
    ∃ h : (canonicalExtensionMap k ℓ e r hr h₁ h₂ f).hom ≫
        (canonicalExtensionMap k ℓ e r hr h₂ h₃ g).hom = 0,
      (ShortComplex.mk _ _ h).ShortExact :=
  ProEtale.LisseMonodromy.IsEquivalenceAt.shortExact_of_stalkEquiv
    (ProEtale.universalLisseMonodromy_isEquivalenceAt ℓ (gmOpen k) (endGenericClosure k)
      (gmEndPoint k e)) _ _
    (canonicalExtensionStalkEquiv k ℓ e r hr V₁ h₁) (canonicalExtensionStalkEquiv k ℓ e r hr V₂ h₂)
    (canonicalExtensionStalkEquiv k ℓ e r hr V₃ h₃) f.toLinearMap g.toLinearMap
    (canonicalExtensionStalkEquiv_gmStalkMap k ℓ e r hr h₁ h₂ f)
    (canonicalExtensionStalkEquiv_gmStalkMap k ℓ e r hr h₂ h₃ g) hf hg hfg

/-- **Tensor products.** `V ⊗ W` is continuous, the tensor product of the canonical extensions of
`V` and `W` is lisse, and the canonical extension of `V ⊗ W` is isomorphic to it. -/
theorem canonicalExtension_tensor
    (V W : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k))
    (hV : IsLadicContinuous ℓ V) (hW : IsLadicContinuous ℓ W) :
    let VW := FiniteRepresentation.of (V.representation.tprod W.representation)
    let FVW := (CategoryTheory.Mod.tensorLeft (canonicalExtension k ℓ e r hr W hW).obj).obj
      (canonicalExtension k ℓ e r hr V hV).obj
    ∃ (hVW : IsLadicContinuous ℓ VW) (hl : ProEtale.IsAdicLisseSheaf FVW),
      Nonempty (canonicalExtension k ℓ e r hr VW hVW ≅ ⟨FVW, hl⟩) := by
  intro VW FVW
  have hVW : IsLadicContinuous ℓ VW := isLadicContinuous_tprod ℓ V W hV hW
  exact ⟨hVW, ProEtale.IsAdicLisseSheaf.tensorLeft (canonicalExtension k ℓ e r hr V hV).property
    (canonicalExtension k ℓ e r hr W hW).property,
    ProEtale.LisseMonodromy.IsEquivalenceAt.nonempty_iso_lisseTensor
      (ProEtale.universalLisseMonodromy_isEquivalenceAt ℓ (gmOpen k) (endGenericClosure k)
        (gmEndPoint k e))
      (V.representation.comp r) (W.representation.comp r)
      (canonicalExtensionStalkEquiv k ℓ e r hr V hV)
      (canonicalExtensionStalkEquiv_monodromy k ℓ e r hr V hV)
      (canonicalExtensionStalkEquiv k ℓ e r hr W hW)
      (canonicalExtensionStalkEquiv_monodromy k ℓ e r hr W hW)
      (canonicalExtensionStalkEquiv k ℓ e r hr VW hVW)
      (canonicalExtensionStalkEquiv_monodromy k ℓ e r hr VW hVW)⟩

/-- **Constant twists.** For a lisse sheaf `L` on `Spec k`, the local monodromy `V` of its pullback
to the punctured end trait is continuous, and, if the kernel of `r` is contained in the special
cover kernel and the special cover kernel in the geometric fundamental group, the canonical
extension of `V` along `r` is isomorphic to the pullback of `L` to `𝔾_m`. -/
theorem canonicalExtension_upperStar_gmStructure (hloc : ∀ σ, r (gmLocalMonodromy k e σ) = σ)
    (hker : r.ker ≤ coverKernel (gmEndPoint k e) (specialCover k e))
    (hgeo : coverKernel (gmEndPoint k e) (specialCover k e) ≤
      gmGeometricSubgroup k (gmEndPoint k e))
    (L : ProEtale.LisseSheaf ℓ (Spec (.of k))) :
    let V := fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
      (L.upperStar ℓ (puncturedEndToBase k e))
    ∃ hV : IsLadicContinuous ℓ V,
      Nonempty (canonicalExtension k ℓ e r hr V hV ≅ L.upperStar ℓ (gmStructure k)) := by
  intro V
  have hV : IsLadicContinuous ℓ V := isLadicContinuous_fieldMonodromyRepresentation ℓ
    (fieldGaloisToAut_isHomeomorph (endField k) (endGenericClosure k)).continuous _
  refine ⟨hV, ?_⟩
  obtain ⟨φ⟩ := nonempty_iso_canonicalExtension k ℓ e r hr hloc hker V hV
    (L.upperStar ℓ (gmStructure k))
    (fun _ hg v => rep_upperStar_gmStructure_of_mem_gmGeometricSubgroup k ℓ _ L (hgeo hg) v)
    ⟨fieldMonodromyEquivUpperStarGmStructure k ℓ e L⟩
  exact ⟨φ.symm⟩

end Langlands.Henniart.Laumon
