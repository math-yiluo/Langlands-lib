import Langlands.AlgebraicGeometry.Modules.IdealAdicClosedFibre
import Langlands.AlgebraicGeometry.Modules.ProperAdicCohomologyStableImageProof
import Langlands.AlgebraicGeometry.Modules.PushforwardBaseChangeComposition
import Langlands.AlgebraicGeometry.Modules.SectionPullbackBridge
import Langlands.AlgebraicGeometry.Picard.AmpleIsoProof
import Langlands.AlgebraicGeometry.Picard.LineBundleSectionVanishingProof
import Langlands.AlgebraicGeometry.Picard.LineBundleFinitePresentation

/-! # Trivializing a line bundle from its adic restrictions -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.Modules Langlands.AlgebraicGeometry.Modules.DerivedSections
open Langlands.AlgebraicGeometry.Picard Langlands.SchemeModule Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.RegularModel

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R)

/-- The base change of a scheme over an affine base to a quotient of the base ring. -/
abbrev quotientBaseChange (I : Ideal R) : Scheme.{u} :=
  pullback f (Spec.map (IdealAdic.quotientRingHom I))

/-- The first projection from the base change to the total scheme. -/
abbrev quotientBaseChangeι (I : Ideal R) : quotientBaseChange f I ⟶ X :=
  pullback.fst f (Spec.map (IdealAdic.quotientRingHom I))

/-- The second projection from the base change to the quotient spectrum. -/
abbrev quotientBaseChangeHom (I : Ideal R) : quotientBaseChange f I ⟶ Spec (.of (R ⧸ I)) :=
  pullback.snd f (Spec.map (IdealAdic.quotientRingHom I))

/-- The canonical transition of base changes along a nested pair of ideals. -/
def quotientBaseChangeTransition {J I : Ideal R} (h : J ≤ I) :
    quotientBaseChange f I ⟶ quotientBaseChange f J :=
  pullback.lift (quotientBaseChangeι f I)
    (quotientBaseChangeHom f I ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h))) (by
      rw [Category.assoc, ← Spec.map_comp, pullback.condition]
      rfl)

@[reassoc (attr := simp)]
lemma quotientBaseChangeTransition_ι {J I : Ideal R} (h : J ≤ I) :
    quotientBaseChangeTransition f h ≫ quotientBaseChangeι f J = quotientBaseChangeι f I :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma quotientBaseChangeTransition_hom {J I : Ideal R} (h : J ≤ I) :
    quotientBaseChangeTransition f h ≫ quotientBaseChangeHom f J =
      quotientBaseChangeHom f I ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h)) :=
  pullback.lift_snd _ _ _

lemma isPullback_quotientBaseChangeTransition {J I : Ideal R} (h : J ≤ I) :
    IsPullback (quotientBaseChangeTransition f h) (quotientBaseChangeHom f I)
      (quotientBaseChangeHom f J) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h))) := by
  refine IsPullback.of_right ?_ (quotientBaseChangeTransition_hom f h) (IsPullback.of_hasPullback f _)
  rw [quotientBaseChangeTransition_ι, ← Spec.map_comp]
  exact IsPullback.of_hasPullback f (Spec.map (IdealAdic.quotientRingHom I))

/-- Over the spectrum of a local ring, a section of a line bundle that generates on the
closed fibre generates everywhere, by closedness of the image of its non-generation locus. -/
private lemma trivializationOpen_eq_top_of_closedFibre [IsLocalRing R] [IsProper f]
    (L : LineBundle X) (s : GlobalSections L.obj)
    (h : quotientBaseChangeι f (IsLocalRing.maximalIdeal R) ⁻¹ᵁ trivializationOpen L.obj s = ⊤) :
    trivializationOpen L.obj s = ⊤ := by
  let U := trivializationOpen L.obj s
  let b := IsLocalRing.closedPoint R
  have hrange : Set.range (quotientBaseChangeι f (IsLocalRing.maximalIdeal R)) = f ⁻¹' {b} := by
    change Set.range (pullback.fst f (Spec.algebraMap R (IsLocalRing.ResidueField R))) = _
    rw [Scheme.Pullback.range_fst]
    congr 1
    exact Set.range_eq_singleton (fun z => IsLocalRing.PrimeSpectrum.comap_residue R z)
  let V : (Spec R).Opens := ⟨(f '' (U : Set X)ᶜ)ᶜ, (f.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  have hb : b ∈ V := by
    rintro ⟨x, hx, hfx⟩
    have hx' : x ∈ Set.range (quotientBaseChangeι f (IsLocalRing.maximalIdeal R)) := by
      rw [hrange]
      exact Set.mem_singleton_iff.mpr hfx
    obtain ⟨z, rfl⟩ := hx'
    exact hx (show z ∈ quotientBaseChangeι f (IsLocalRing.maximalIdeal R) ⁻¹ᵁ U from
      h.ge (Opens.mem_top z))
  have hV : V = ⊤ := (IsLocalRing.closedPoint_mem_iff V).mp hb
  apply top_le_iff.mp
  intro x _
  by_contra hx
  have hfx : f x ∈ V := hV.ge (Opens.mem_top _)
  exact hfx ⟨x, hx, rfl⟩

private def pullbackTransitionIso {Y Z : Scheme.{u}} (j : Z ⟶ Y) (i : Y ⟶ X)
    (k : Z ⟶ X) (hj : j ≫ i = k) (M : X.Modules) :
    (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback i).obj M) ≅
      (Scheme.Modules.pullback k).obj M :=
  (Scheme.Modules.pullbackComp j i).app M ≪≫ (Scheme.Modules.pullbackCongr hj).app M

/-- The actual maps on the lower and upper quotients of a quasi-coherent module agree with
iterated pullback on sections. -/
private lemma quotientMap_section {I J : Ideal R} (h : J ≤ I)
    {Y Z : Scheme.{u}} {i : Y ⟶ X} {k : Z ⟶ X}
    {g : Y ⟶ Spec (.of (R ⧸ J))} {g' : Z ⟶ Spec (.of (R ⧸ I))}
    (hJ : IsPullback i g f (Spec.map (IdealAdic.quotientRingHom J)))
    (hI : IsPullback k g' f (Spec.map (IdealAdic.quotientRingHom I)))
    (j : Z ⟶ Y) (hj : j ≫ i = k) (M : X.Modules) [M.IsQuasicoherent]
    (t : Γ((Scheme.Modules.pullback i).obj M, ⊤)) :
    (IdealAdic.closedFibreIso hI M).hom.app ⊤ ((IdealAdic.quotientMap f h M).app ⊤
      ((IdealAdic.closedFibreIso hJ M).inv.app ⊤ t)) =
      (pullbackTransitionIso j i k hj M).hom.app ⊤
        (sectionPullback j ((Scheme.Modules.pullback i).obj M) ⊤ t) := by
  subst k
  let E := IdealAdic.closedFibreIso hJ M
  let E' := IdealAdic.closedFibreIso hI M
  let N := (Scheme.Modules.pullback i).obj M
  let N' := (Scheme.Modules.pullback (j ≫ i)).obj M
  let T : (Scheme.Modules.pushforward i).obj N ⟶ (Scheme.Modules.pushforward (j ≫ i)).obj N' :=
    (Scheme.Modules.pushforward i).map ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app N) ≫
      (Scheme.Modules.pushforward i).map ((Scheme.Modules.pushforward j).map
        ((Scheme.Modules.pullbackComp j i).hom.app M)) ≫
      (Scheme.Modules.pushforwardComp j i).hom.app N'
  have hunit : (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M ≫ T =
      (Scheme.Modules.pullbackPushforwardAdjunction (j ≫ i)).unit.app M :=
    (unit_pullbackComp_hom i j M).symm
  have hpJ : IdealAdic.projection f J M ≫ E.hom =
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M :=
    IdealAdic.projection_closedFibreIso_hom hJ M
  have hpI : IdealAdic.projection f I M ≫ E'.hom =
      (Scheme.Modules.pullbackPushforwardAdjunction (j ≫ i)).unit.app M :=
    IdealAdic.projection_closedFibreIso_hom hI M
  have hc : IdealAdic.quotientMap f h M ≫ E'.hom = E.hom ≫ T := by
    apply (cancel_epi (IdealAdic.projection f J M)).1
    simp only [← Category.assoc, IdealAdic.projection_quotientMap, hpI, hpJ, hunit]
  change E'.hom.app ⊤ ((IdealAdic.quotientMap f h M).app ⊤ (E.inv.app ⊤ t)) = _
  have he : E.hom.app ⊤ (E.inv.app ⊤ t) = t := by
    change (E.inv.app ⊤ ≫ E.hom.app ⊤) t = t
    rw [← Scheme.Modules.Hom.comp_app, E.inv_hom_id, Scheme.Modules.Hom.id_app]
    rfl
  calc
    _ = (IdealAdic.quotientMap f h M ≫ E'.hom).app ⊤ (E.inv.app ⊤ t) := rfl
    _ = T.app ⊤ t := by
      rw [hc, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, he]
    _ = _ := by
      simp only [T, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
        pullbackTransitionIso, Scheme.Modules.pullbackCongr, Iso.trans_hom]
      rfl

/-- The stable-image equality in degree zero lets every section from one sufficiently high
thickening lift as far as the first quotient. -/
private lemma exists_section_lifting_first_quotient [IsNoetherianRing R] [IsProper f]
    (I : Ideal R) (M : X.Modules) [M.IsQuasicoherent] (hM : HasFiniteAffineSections M) :
    ∃ (n : ℕ) (hn : 0 < n), ∀ t : Γ(IdealAdic.quotient f (I ^ n) M, ⊤),
      ∃ s : Γ(M, ⊤), (IdealAdic.projection f I M).app ⊤ s =
        (IdealAdic.quotientMap f (Ideal.pow_le_self hn.ne') M).app ⊤ t := by
  obtain ⟨c, hc⟩ := properAdicCohomologyStableImage R I X f inferInstance M inferInstance hM 0
  let n := 1 + c
  have hn : 0 < n := by omega
  let F := relativeCohomology f 0
  let G := relativeGlobalSections f
  let e : F ≅ G := relativeCohomologyZeroIso f
  let p := IdealAdic.projection f I M
  let q := IdealAdic.quotientMap f (Ideal.pow_le_self (I := I) hn.ne') M
  have hrange' (K : Ideal R) (he : K = I) (hK : I ^ n ≤ K) :
      LinearMap.range (F.map (IdealAdic.quotientMap f hK M)).hom =
        LinearMap.range (F.map (IdealAdic.projection f K M)).hom →
        LinearMap.range (F.map q).hom = LinearMap.range (F.map p).hom := by
    subst K
    exact id
  have hrange := hrange' (I ^ 1) (pow_one I)
    (Ideal.pow_le_pow_right (Nat.le_add_right 1 c)) (hc 1 n le_rfl)
  refine ⟨n, hn, fun t => ?_⟩
  let t' := e.inv.app _ t
  have ht : (F.map q) t' ∈ LinearMap.range (F.map p).hom := by
    rw [← hrange]
    exact ⟨t', rfl⟩
  obtain ⟨s', hs'⟩ := ht
  refine ⟨e.hom.app M s', ?_⟩
  change (G.map p) (e.hom.app M s') = (G.map q) t
  have hs : (G.map p) (e.hom.app M s') = e.hom.app _ ((F.map p) s') :=
    (ConcreteCategory.congr_hom (e.hom.naturality p) s').symm
  have ht'' : e.hom.app _ ((F.map q) t') = (G.map q) t := by
    rw [show e.hom.app _ ((F.map q) t') = (G.map q) (e.hom.app _ t') from
      ConcreteCategory.congr_hom (e.hom.naturality q) t']
    simp [t', ← ConcreteCategory.comp_apply]
  exact hs.trans ((congrArg (e.hom.app _) hs').trans ht'')

/-- Pulling a global section back to a quotient base change is its image in the actual
quotient module, transported along the canonical closed-fibre comparison. -/
private lemma sectionPullback_eq_closedFibreIso {I : Ideal R} {Z : Scheme.{u}} {k : Z ⟶ X}
    {g' : Z ⟶ Spec (.of (R ⧸ I))}
    (hI : IsPullback k g' f (Spec.map (IdealAdic.quotientRingHom I)))
    (M : X.Modules) [M.IsQuasicoherent] (s : Γ(M, ⊤)) :
    sectionPullback k M ⊤ s =
      (IdealAdic.closedFibreIso hI M).hom.app ⊤ ((IdealAdic.projection f I M).app ⊤ s) := by
  change ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app M).app ⊤ s = _
  rw [← IdealAdic.projection_closedFibreIso_hom hI M]
  rfl

/-- The section corresponding to `1` under a trivialization generates everywhere. -/
private lemma trivializationOpen_inv_one {Y : Scheme.{u}} (N : Y.Modules)
    (ε : N ≅ structureModule Y) :
    trivializationOpen N (ε.inv.app ⊤ (1 : Γ(Y, ⊤))) = ⊤ := by
  change trivializationOpen N (ε.symm.hom.app ⊤ (1 : Γ(Y, ⊤))) = ⊤
  rw [trivializationOpen_mapIso]
  exact trivializationOpen_one Y

/-- If the pullback of a section along `k = j ≫ i` is the pullback along `j` of a
generating section on `Y`, then the original section generates on the image of `k`. -/
private lemma preimage_trivializationOpen_eq_top {Y Z : Scheme.{u}} (j : Z ⟶ Y) (i : Y ⟶ X)
    (k : Z ⟶ X) (hj : j ≫ i = k) (L : LineBundle X) (s : GlobalSections L.obj)
    (t : GlobalSections ((Scheme.Modules.pullback i).obj L.obj))
    (hs : sectionPullback k L.obj ⊤ s =
      (pullbackTransitionIso j i k hj L.obj).hom.app ⊤
        (sectionPullback j ((Scheme.Modules.pullback i).obj L.obj) ⊤ t))
    (ht : trivializationOpen ((Scheme.Modules.pullback i).obj L.obj) t = ⊤) :
    k ⁻¹ᵁ trivializationOpen L.obj s = ⊤ := by
  let L' : LineBundle Y := ⟨(Scheme.Modules.pullback i).obj L.obj, L.property.pullback i⟩
  have ht' : j ⁻¹ᵁ trivializationOpen L'.obj t = ⊤ := by
    change j ⁻¹ᵁ trivializationOpen ((Scheme.Modules.pullback i).obj L.obj) t = ⊤
    rw [ht]
    exact Scheme.Hom.preimage_top j
  rw [← lineBundlePullbackSectionOpen X _ k L s, pullbackSection_eq_sectionPullback, hs,
    trivializationOpen_mapIso, ← pullbackSection_eq_sectionPullback]
  exact (lineBundlePullbackSectionOpen _ _ j L' t).trans ht'

/-- If sections of the higher quotient lift to the first quotient, the unit section of a
trivialized higher thickening produces a global section generating along the first closed
fibre. -/
private lemma exists_preimage_trivializationOpen_eq_top {I J : Ideal R} (hJI : J ≤ I)
    {Y Z : Scheme.{u}} {i : Y ⟶ X} {k : Z ⟶ X}
    {g : Y ⟶ Spec (.of (R ⧸ J))} {g' : Z ⟶ Spec (.of (R ⧸ I))}
    (hJ : IsPullback i g f (Spec.map (IdealAdic.quotientRingHom J)))
    (hI : IsPullback k g' f (Spec.map (IdealAdic.quotientRingHom I)))
    (j : Z ⟶ Y) (hj : j ≫ i = k) (L : LineBundle X) [L.obj.IsQuasicoherent]
    (ε : (Scheme.Modules.pullback i).obj L.obj ≅ structureModule Y)
    (hlift : ∀ t : Γ(IdealAdic.quotient f J L.obj, ⊤), ∃ s : Γ(L.obj, ⊤),
      (IdealAdic.projection f I L.obj).app ⊤ s = (IdealAdic.quotientMap f hJI L.obj).app ⊤ t) :
    ∃ s : GlobalSections L.obj, k ⁻¹ᵁ trivializationOpen L.obj s = ⊤ := by
  let t : Γ((Scheme.Modules.pullback i).obj L.obj, ⊤) := ε.inv.app ⊤ (1 : Γ(Y, ⊤))
  obtain ⟨s, hs⟩ := hlift ((IdealAdic.closedFibreIso hJ L.obj).inv.app ⊤ t)
  refine ⟨s, preimage_trivializationOpen_eq_top j i k hj L s t ?_
    (trivializationOpen_inv_one _ ε)⟩
  exact (sectionPullback_eq_closedFibreIso f hI L.obj s).trans
    ((congrArg ((IdealAdic.closedFibreIso hI L.obj).hom.app ⊤) hs).trans
      (quotientMap_section f hJI hJ hI j hj L.obj t))

/-- An invertible sheaf on a proper scheme over a noetherian local ring is trivial
if its pullback to every positive adic thickening of the closed fibre is trivial. -/
lemma nonempty_iso_unit_of_trivial_on_thickenings [IsLocalRing R] [IsNoetherianRing R]
    [IsProper f] (L : LineBundle X)
    (hL : ∀ n : ℕ, 0 < n → Nonempty
      ((Scheme.Modules.pullback (quotientBaseChangeι f ((IsLocalRing.maximalIdeal R) ^ n))).obj L.obj ≅
        structureModule (quotientBaseChange f ((IsLocalRing.maximalIdeal R) ^ n)))) :
    Nonempty (L.obj ≅ structureModule X) := by
  have : L.obj.IsQuasicoherent := L.property.isQuasicoherent
  have : L.obj.IsFinitePresentation := L.property.isFinitePresentation
  obtain ⟨n, hn, hlift⟩ := exists_section_lifting_first_quotient f (IsLocalRing.maximalIdeal R)
    L.obj (hasFiniteAffineSections_of_isFinitePresentation L.obj)
  obtain ⟨ε⟩ := hL n hn
  obtain ⟨s, hk⟩ := exists_preimage_trivializationOpen_eq_top f (Ideal.pow_le_self hn.ne')
    (IsPullback.of_hasPullback f
      (Spec.map (IdealAdic.quotientRingHom ((IsLocalRing.maximalIdeal R) ^ n))))
    (IsPullback.of_hasPullback f (Spec.map (IdealAdic.quotientRingHom (IsLocalRing.maximalIdeal R))))
    (quotientBaseChangeTransition f (Ideal.pow_le_self hn.ne'))
    (quotientBaseChangeTransition_ι f (Ideal.pow_le_self hn.ne')) L ε hlift
  have hsIso := isIso_sectionHom_of_trivializationOpen_eq_top L.obj s
    (trivializationOpen_eq_top_of_closedFibre f L s hk)
  exact ⟨(asIso (sectionHom L.obj s)).symm⟩

end Langlands.AbelianScheme.RegularModel
