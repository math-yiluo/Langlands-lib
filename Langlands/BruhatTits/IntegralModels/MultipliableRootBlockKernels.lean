import Langlands.BruhatTits.IntegralModels.MinimalCongruentFactorModels
import Langlands.BruhatTits.IntegralModels.RootModelPresentationIso
import Langlands.BruhatTits.IntegralModels.RootDepthKernelMultipliable
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockTransitions
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelIso

/-! # Special-fibre kernels between block models of a multipliable root

For a relative root `a` whose double `2a` is a relative root, and depths `r ≤ s`, the
special-fibre kernel of every homomorphism extending the identity between smooth models of the
root group of `a` whose integral points map onto the blocks `U_{a,x,s} U_{2a,x,s}` and
`U_{a,x,r} U_{2a,x,r}` is smooth, connected and unipotent (the analogue of KP Lemma C.5.3 for
the blocks).

The proof transports the kernel along model isomorphisms: smooth models with the same
integral points are isomorphic (smooth homomorphisms extend over the maximal unramified
integers), and a second representative of the root subgroup is identified with the given one
by retargeting.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.BruhatTits.IntegralModels

section Transport

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **Kernel transport along a retargeting.** Let `e : U ≅ W` be an isomorphism of group
schemes over `K`, let `N, N'` be smooth models of `U` and `Q, Q'` smooth models of `W` such that
`e` maps the integral points of `N` and `N'` onto those of `Q` and `Q'`. If smooth
homomorphisms extend over `R`, then the special-fibre kernel of any homomorphism `N' → N`
extending the identity is smooth, connected and unipotent as soon as that of one homomorphism
`Q' → Q` extending the identity is. -/
theorem specialFibreKernel_properties_of_retarget
    (hext : IntegralModel.HasSmoothHomExtension (R := R) (L := K))
    {U W : GroupScheme (Spec (CommRingCat.of K))} (e : U ≅ W)
    (N N' : IntegralModel R K U) (hN : N.IsSmooth) (hN' : N'.IsSmooth)
    (Q Q' : IntegralModel R K W) (hQ : Q.IsSmooth) (hQ' : Q'.IsSmooth)
    (hpts : N.integralPoints.map (rationalPoints.map e.hom) = Q.integralPoints)
    (hpts' : N'.integralPoints.map (rationalPoints.map e.hom) = Q'.integralPoints)
    (ψ : Q'.Hom Q (𝟙 W))
    (hψ : Smooth (kernel ψ.specialFibreMap).X.hom ∧
      ConnectedSpace (kernel ψ.specialFibreMap).X.left ∧
        IsUnipotent (kernel ψ.specialFibreMap))
    (f : N'.Hom N (𝟙 U)) :
    Smooth (kernel f.specialFibreMap).X.hom ∧
      ConnectedSpace (kernel f.specialFibreMap).X.left ∧
        IsUnipotent (kernel f.specialFibreMap) := by
  have hid : ∀ g : rationalPoints W, rationalPoints.map (𝟙 W) g = g := by
    intro g
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  have hNr : (N.retarget e).integralPoints = Q.integralPoints := by
    rw [IntegralModel.retarget_integralPoints, hpts]
  have hNs : (N'.retarget e).integralPoints = Q'.integralPoints := by
    rw [IntegralModel.retarget_integralPoints, hpts']
  obtain ⟨a₁⟩ := hext _ _ (𝟙 W) (N'.retarget e) Q' hN' fun t ht => by
    rw [hid, ← hNs]
    exact ht
  obtain ⟨a₂⟩ := hext _ _ (𝟙 W) Q' (N'.retarget e) hQ' fun t ht => by
    rw [hid, hNs]
    exact ht
  obtain ⟨b₁⟩ := hext _ _ (𝟙 W) (N.retarget e) Q hN fun t ht => by
    rw [hid, ← hNr]
    exact ht
  obtain ⟨b₂⟩ := hext _ _ (𝟙 W) Q (N.retarget e) hQ fun t ht => by
    rw [hid, hNr]
    exact ht
  let f' : (N'.retarget e).Hom (N.retarget e) (𝟙 W) :=
    { hom := f.hom
      generic_comm := by
        change _ ≫ (N.genericIso.hom ≫ e.hom) = (N'.genericIso.hom ≫ e.hom) ≫ 𝟙 _
        rw [← Category.assoc, f.generic_comm]
        simp }
  exact IntegralModel.Iso.specialFibreKernel_properties
    (IntegralModel.Iso.ofHoms (f := CategoryTheory.Iso.refl W) a₁ a₂)
    (IntegralModel.Iso.ofHoms (f := CategoryTheory.Iso.refl W) b₁ b₂)
    f' ψ hψ

omit [IsLocalRing R] in
/-- If `e : U ≅ W` satisfies `e ≫ p = q` for homomorphisms `q : U → G` and `p : W → G` with
`p` injective on rational points, and models `N` of `U` and `Q` of `W` have integral points
with the same image in `G(K)`, then `e` maps the integral points of `N` onto those of `Q`. -/
theorem integralPoints_map_eq_of_image_eq
    {U W G : GroupScheme (Spec (CommRingCat.of K))} (e : U ≅ W) (q : U ⟶ G) (p : W ⟶ G)
    (he : e.hom ≫ p = q) (hp : Function.Injective (rationalPoints.map p))
    (N : IntegralModel R K U) (Q : IntegralModel R K W)
    (h : ((N.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
        Set (rationalPoints G)) =
      ((Q.integralPoints.map (rationalPoints.map p) : Subgroup (rationalPoints G)) :
        Set (rationalPoints G))) :
    N.integralPoints.map (rationalPoints.map e.hom) = Q.integralPoints := by
  apply Subgroup.map_injective hp
  have hcomp : (rationalPoints.map p).comp (rationalPoints.map e.hom) = rationalPoints.map q := by
    apply MonoidHom.ext
    intro z
    simpa only [MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom,
      Category.assoc] using congrArg (fun t : U ⟶ G => z ≫ t.hom.hom) he
  rw [Subgroup.map_map, hcomp]
  exact SetLike.coe_injective h

/-- **Kernel transport between representatives.** Let `q : U → G` and `p : W → G` represent
the same subgroup functor of `G`. Let `N, N'` be smooth models of `U` and `Q, Q'` smooth models
of `W` whose integral points have the same images in `G(K)` under `q` and `p` respectively. If
smooth homomorphisms extend over `R` and some homomorphism `Q' → Q` extending the identity has
smooth, connected, unipotent special-fibre kernel, then so does every homomorphism `N' → N`
extending the identity. -/
theorem specialFibreKernel_properties_of_representations
    (hext : IntegralModel.HasSmoothHomExtension (R := R) (L := K))
    {U W G : GroupScheme (Spec (CommRingCat.of K))} {S : SubgroupFunctor G}
    {q : U ⟶ G} {p : W ⟶ G} (hq : S.IsRepresentedBy q) (hp : S.IsRepresentedBy p)
    (N N' : IntegralModel R K U) (hN : N.IsSmooth) (hN' : N'.IsSmooth)
    (Q Q' : IntegralModel R K W) (hQ : Q.IsSmooth) (hQ' : Q'.IsSmooth)
    (hpts : ((N.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
        Set (rationalPoints G)) =
      ((Q.integralPoints.map (rationalPoints.map p) : Subgroup (rationalPoints G)) :
        Set (rationalPoints G)))
    (hpts' : ((N'.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
        Set (rationalPoints G)) =
      ((Q'.integralPoints.map (rationalPoints.map p) : Subgroup (rationalPoints G)) :
        Set (rationalPoints G)))
    (ψ : Q'.Hom Q (𝟙 W))
    (hψ : Smooth (kernel ψ.specialFibreMap).X.hom ∧
      ConnectedSpace (kernel ψ.specialFibreMap).X.left ∧
        IsUnipotent (kernel ψ.specialFibreMap))
    (f : N'.Hom N (𝟙 U)) :
    Smooth (kernel f.specialFibreMap).X.hom ∧
      ConnectedSpace (kernel f.specialFibreMap).X.left ∧
        IsUnipotent (kernel f.specialFibreMap) := by
  let e : U ≅ W := hq.isoOfIsRepresentedBy hp
  have he : e.hom ≫ p = q := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp hq hp
  have hpinj : Function.Injective (rationalPoints.map p) := fun y z h =>
    hp.1.right_cancellation y z h
  exact specialFibreKernel_properties_of_retarget hext e N N' hN hN' Q Q' hQ hQ'
    (integralPoints_map_eq_of_image_eq e q p he hpinj N Q hpts)
    (integralPoints_map_eq_of_image_eq e q p he hpinj N' Q' hpts') ψ hψ f

end Transport

end Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.ValuedUnitaryRootGroupCoordinates

open SU3Root BruhatTits.IntegralModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
  {B : MaximalUnramified.BuildingData F G} {a : relativeRoots B.i}
  (P : ValuedUnitaryRootGroupCoordinates B a)

/-- **Kernels between models with block images.** Let `a` be a relative root whose double is a
relative root, let `P` be valued unitary coordinates satisfying `P.IsDoubleRootCentral`, and let
`q : U → G` represent the root subgroup of `a`. If smooth models `M, M'` of `U` over a valuation
ring equal to that of `K` have integral points mapping onto the blocks
`U_{a,x,r} U_{2a,x,r}` and `U_{a,x,s} U_{2a,x,s}` for real `r ≤ s`, and smooth homomorphisms extend
over that ring, then every homomorphism `M' → M` extending the identity has smooth, connected,
unipotent special-fibre kernel. -/
theorem specialFibreKernel_properties_of_blocks (hP : P.IsDoubleRootCentral)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i)
    {O : ValuationSubring (inertiaFixedField F)}
    (hO : (MaximalUnramified.valuation F).valuationSubring = O)
    (hext : IntegralModel.HasSmoothHomExtension (R := O) (L := inertiaFixedField F))
    {U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} {q : U ⟶ G}
    (hq : (RelativeRoot.subgroup B.i a).IsRepresentedBy q) (x : B.Apartment) {r s : ℝ}
    (hrs : r ≤ s)
    (M M' : IntegralModel O (inertiaFixedField F) U) (hM : M.IsSmooth) (hM' : M'.IsSmooth)
    (hMr : ((M.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
        Set (rationalPoints G)) = B.apartment.filtrationBlock x (fun _ => r) a)
    (hMs : ((M'.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
        Set (rationalPoints G)) = B.apartment.filtrationBlock x (fun _ => s) a)
    (φ : M'.Hom M (𝟙 U)) :
    Smooth (kernel φ.specialFibreMap).X.hom ∧
      ConnectedSpace (kernel φ.specialFibreMap).X.left ∧
        IsUnipotent (kernel φ.specialFibreMap) := by
  subst hO
  obtain ⟨ψ, hψ⟩ := P.exists_blockModel_transition x hrs
  exact specialFibreKernel_properties_of_representations hext hq P.isRootSubgroup M M' hM hM'
    (P.blockModel x r) (P.blockModel x s) (P.blockModel_isSmooth x r) (P.blockModel_isSmooth x s)
    (hMr.trans (P.blockModel_integralPoints_map hP h2 x r).symm)
    (hMs.trans (P.blockModel_integralPoints_map hP h2 x s).symm) ψ hψ φ

end Langlands.Geometry.Building.ValuedUnitaryRootGroupCoordinates

namespace Langlands.BruhatTits.IntegralModels

/-- **Kernels between multipliable root blocks** (the analogue of KP Lemma C.5.3 for the blocks
`U_{a,x,r} U_{2a,x,r}`). This proves `MultipliableRootBlockKernelStatement`: choose valued unitary
coordinates satisfying `IsDoubleRootCentral`, identify both blocks with the images of restricted
unitary lattice models, and compare the kernels with that of the lattice transition. -/
theorem multipliableRootBlockKernel : MultipliableRootBlockKernelStatement.{u} := by
  intro F _ _ _ _ G _ C x a h2 U _ q hq r s hrs M M' hM hM' hMr hMs φ
  obtain ⟨P, hP⟩ := exists_valuedUnitaryRootGroupCoordinates_double C a h2
  exact P.specialFibreKernel_properties_of_blocks hP h2 (MaximalUnramified.valuationSubring_eq F)
    (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F) hq x
    (NNReal.coe_le_coe.mpr hrs) M M' hM hM' hMr hMs φ

end Langlands.BruhatTits.IntegralModels
