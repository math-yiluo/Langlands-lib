import Langlands.Ngo.Hitchin.LinearDiscTrivializationProof
import Langlands.Ngo.Hitchin.LinearFlatJetEvaluation

/-! # Local arcs in frames of a linear coefficient scheme -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Scheme.Modules

namespace Langlands.Ngo.Nonstandard.MarkedDisc
open Hitchin Hitchin.JetFlat Hitchin.LinearDisc

section Coordinates
variable {J : Type u} {D : Scheme.{u}} (P : Over D)
    (c : ∀ S : Over D, (S ⟶ P) ≃ (J → Γ(S.left, ⊤)))
    (hc : ∀ {S S' : Over D} (g : S' ⟶ S) (x : S ⟶ P) (j : J),
      c S' (g ≫ x) j = g.left.appTop (c S x j))

theorem isoOfCoordinates_apply {S : Over D} (x : S ⟶ P) (j : J) :
    (x.left ≫ (isoOfCoordinates P c hc).hom.left).appTop (AffineSpace.coord D j) = c S x j := by
  let f := (affineEquiv P).symm (c P (𝟙 P))
  rw [Scheme.Hom.comp_appTop]
  change x.left.appTop (affineEquiv P f j) = c S x j
  rw [show affineEquiv P f = _ from (affineEquiv P).apply_symm_apply (c P (𝟙 P)),
    ← hc x (𝟙 P) j, Category.comp_id]

variable {R S : Type u} [CommRing R] [CommRing S]

theorem scalar_coord (b : sp S ⟶ sp (MvPolynomial J R)) (j : J) :
    scalar (coord b j) = b.appTop (scalar (MvPolynomial.X j)) := by
  have h := app_scalar (Spec.preimage b).hom (MvPolynomial.X j)
  rw [sm, CommRingCat.ofHom_hom, Spec.map_preimage] at h
  exact h.symm

theorem scalar_affine (b : sp S ⟶ 𝔸(J; sp R)) (j : J) :
    scalar (coord (b ≫ (AffineSpace.SpecIso J (.of R)).hom) j) =
      b.appTop (AffineSpace.coord _ j) := by
  rw [scalar_coord]
  change (b ≫ (AffineSpace.SpecIso J (.of R)).hom).appTop
    ((Scheme.ΓSpecIso (.of (MvPolynomial J (CommRingCat.of R)))).inv (MvPolynomial.X j)) = _
  rw [← AffineSpace.SpecIso_inv_appTop_coord, ← ConcreteCategory.comp_apply,
    ← Scheme.Hom.comp_appTop, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Coordinates

variable {k K F : Type u} [Field k] [Field K] [Field F] {X : Over (sp k)}
    {C : Over X.left} {ι : Type u} {E : ι → X.left.Modules} (L : LinearStructure C E)
    {r : ι → ℕ} {t : sp K ⟶ sp k} (d : FormalDisc X t)

/-- Free frames over the original power series ring. -/
abbrev Frames (E : ι → X.left.Modules) (r : ι → ℕ) (d : FormalDisc X t) :=
  ∀ i, SheafOfModules.free (R := (sp (PowerSeries K)).ringCatSheaf) (ULift.{u} (Fin (r i))) ≅
    (Scheme.Modules.pullback d.toCurve).obj (E i)

def chooseFrames (hr : ∀ i, IsLocallyFreeOfRank (E i) (r i)) : Frames E r d :=
  fun i => (freeOnLocal d.toCurve (hr i)).some

variable (a : Frames E r d)

def framedChart : DiscTrivialization C d (Σ i, Fin (r i)) where
  iso := (Over.forget _).mapIso (isoOfCoordinates _ (pointEquiv d.toCurve L a)
    (pointEquiv_natural d.toCurve L a)) ≪≫ AffineSpace.SpecIso _ (.of (PowerSeries K))
  «over» := by
    let R := CommRingCat.of (PowerSeries K)
    let f := isoOfCoordinates _ (pointEquiv d.toCurve L a) (pointEquiv_natural d.toCurve L a)
    change (f.hom.left ≫ (AffineSpace.SpecIso _ R).hom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Σ i, Fin (r i)) (R := R))) = _
    rw [← AffineSpace.SpecIso_inv_over, Category.assoc, Iso.hom_inv_id_assoc]
    exact f.hom.w

variable {σ : sp F ⟶ sp k} (φ : K →+* F) (h : sm φ ≫ t = σ)

abbrev arcTest (φ : K →+* F) : Over (sp (PowerSeries K)) := Over.mk (sm (PowerSeries.map φ))

def arcMap : (Over.map d.toCurve).obj (arcTest φ) ⟶ family X (Over.mk σ) :=
  Over.homMk (d.extend φ h) (pullback.lift_snd ..)

/-- Read an arc by pulling the global sections to the disc and taking their
coefficients in the pulled frames. -/
theorem framedChart_arc (s : Parameter X C (Over.mk σ)) (i : ι) (j : Fin (r i)) :
    scalar (localArc φ d h (framedChart L d a) s ⟨i, j⟩) =
      (basis (B := Over.mk d.toCurve) (M := E i) (a i) (toBase d.toCurve (arcTest φ))).equivFun
        (mapLinear (E i) (arcMap d φ h) (L.equiv _ s i)) j := by
  let x : arcTest φ ⟶ (Over.pullback d.toCurve).obj C :=
    Over.homMk (pullback.lift (d.extend φ h ≫ s.left) (sm (PowerSeries.map φ))
      (d.extend_parameter φ h s)) (pullback.lift_snd ..)
  have hx : ((Over.mapPullbackAdj d.toCurve).homEquiv (arcTest φ) C).symm x = arcMap d φ h ≫ s := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst ..
  let f := isoOfCoordinates _ (pointEquiv d.toCurve L a) (pointEquiv_natural d.toCurve L a)
  change scalar (coord (x.left ≫ f.hom.left ≫ (AffineSpace.SpecIso _ (.of (PowerSeries K))).hom)
    ⟨i, j⟩) = _
  rw [← Category.assoc, scalar_affine]
  refine (isoOfCoordinates_apply _ (pointEquiv d.toCurve L a)
    (pointEquiv_natural d.toCurve L a) x ⟨i, j⟩).trans ?_
  change (basis (B := Over.mk d.toCurve) (M := E i) (a i) (toBase d.toCurve (arcTest φ))).equivFun
    (L.equiv _ (((Over.mapPullbackAdj d.toCurve).homEquiv (arcTest φ) C).symm x) i) j = _
  rw [hx, L.natural]
  rfl

variable {U : Type u} [AddCommGroup U] [Module F U] {s : U → Parameter X C (Over.mk σ)}

/-- A parametrization linear in each global coefficient section. -/
structure LinearSections (s : U → Parameter X C (Over.mk σ)) : Prop where
  add (x y : U) (i : ι) : L.equiv _ (s (x + y)) i = L.equiv _ (s x) i + L.equiv _ (s y) i
  smul (b : F) (x : U) (i : ι) : L.equiv _ (s (b • x)) i =
    (projection X (Over.mk σ)).appTop (scalar b) • L.equiv _ (s x) i

private theorem scalar_pull {Y : Scheme.{u}} (g : sp (PowerSeries F) ⟶ Y) (p : Y ⟶ sp F)
    (he : g ≫ p = sm (PowerSeries.C (R := F))) (b : F) :
    g.appTop (p.appTop (scalar b)) = scalar (PowerSeries.C b) := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, he, app_scalar]

theorem arcMap_scalar (b : F) :
    (arcMap d φ h).left.appTop ((projection X (Over.mk σ)).appTop (scalar b)) =
      scalar (PowerSeries.C b) := by
  exact scalar_pull (d.extend φ h) (projection X (Over.mk σ)) (pullback.lift_fst ..) b

theorem scalar_injective (R : Type u) [CommRing R] : Function.Injective (scalar (R := R)) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv.injective

theorem framedChart_linear (hs : LinearSections L s) (j : Σ i, Fin (r i)) :
    IsLinearMap F (fun x => localArc φ d h (framedChart L d a) (s x) j) := by
  obtain ⟨i, j⟩ := j
  constructor
  · intro x y
    apply scalar_injective
    have ha (p q : PowerSeries F) : scalar (p + q) = scalar p + scalar q :=
      map_add (Scheme.ΓSpecIso (.of (PowerSeries F))).inv.hom p q
    rw [ha, framedChart_arc, framedChart_arc, framedChart_arc, hs.add, map_add, map_add,
      Pi.add_apply]
  · intro b x
    apply scalar_injective
    have hm (p q : PowerSeries F) : scalar (p * q) = scalar p * scalar q :=
      map_mul (Scheme.ΓSpecIso (.of (PowerSeries F))).inv.hom p q
    rw [PowerSeries.smul_eq_C_mul, hm, framedChart_arc, framedChart_arc, hs.smul,
      LinearMap.map_smulₛₗ, map_smul, Pi.smul_apply, smul_eq_mul]
    exact congrArg (· * _) (arcMap_scalar d φ h b)

theorem framedTuple_linear {n : ℕ} (δ : Fin n → FormalDisc X t) (a : ∀ i, Frames E r (δ i))
    (hs : LinearSections L s) (N : ℕ) :
    IsLinearMap F (fun x => jetTuple (N := N) φ h δ
      (fun i => framedChart L (δ i) (a i)) (s x)) := by
  constructor
  · intro x y
    funext j
    simp only [jetTuple, Pi.add_apply, (framedChart_linear L (δ j.1) (a j.1) φ h hs j.2.1).map_add, map_add]
  · intro b x
    funext j
    simp only [jetTuple, Pi.smul_apply, (framedChart_linear L (δ j.1) (a j.1) φ h hs j.2.1).map_smul,
      PowerSeries.coeff_smul]

end Langlands.Ngo.Nonstandard.MarkedDisc
