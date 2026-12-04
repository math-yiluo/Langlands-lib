import Langlands.Correspondence.Laumon.CurveEndomorphismGraphCoincidence
import Langlands.Correspondence.Laumon.SectionCoincidenceDiagonalClass
import Langlands.Correspondence.Laumon.SectionCoincidenceLocalTermComparison
import Langlands.Correspondence.Laumon.SupportedClassUnitEndomorphism
import Langlands.Correspondence.Laumon.AffineLineSupportedUnit
import Langlands.Correspondence.Laumon.CoincidenceCoordinateFactor
import Langlands.Correspondence.Laumon.IsolatedSupportNeighbourhood
import Langlands.Correspondence.Laumon.PolynomialPowerSupportedClass
import WeilConjectures.SmoothPurity.TateTwistDualizable
import WeilConjectures.TraceFormula.FixedPointScheme

/-!
# Proportionality of local terms for coincidence of sections

The supported class is compared with the zero fibre of a fixed diagonal
chart. On a neighbourhood of a one-point coincidence component its defining
function is a unit times the power of a fixed coordinate. The polynomial
power calculation produces the stalk length, and the coefficient comparison
on the reduced support is independent of the moving section.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

open Scheme

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "L[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "R[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "E[" f "]" => boundedConstructibleUpperShriek ℓ f
local notation "J[" f "]" => boundedConstructibleUpperShriekAdjunction ℓ f
local notation "unit(" W ")" => (𝟙_ D[W])
local notation "T" => boundedConstructibleTateTwist ℓ (point k) 1 2
set_option quotPrecheck false in
local notation "C[" W "]" => L[toPoint W].obj T
local notation "A" => relativeAffineLine (point k)
local notation "o" => relativeLineZero (point k)
local notation "coord" => AffineSpace.lineCoord (Spec (CommRingCat.of k))

section PointPullback

variable {S V : Over (Spec (.of k))}
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]

private theorem supportedClassPullbackFromPoint_cast_point {x y : RationalPoint S}
    {a : RationalPoint V} {v : V ⟶ S} (h : x = y) (sx : IsPullback (𝟙 (point k)) a x v)
    (sy : IsPullback (𝟙 (point k)) a y v) (z : R[y].obj unit(point k) ⟶ C[S]) :
    supportedClassPullbackFromPoint ℓ T sx
        (eqToHom (congrArg (fun w : RationalPoint S ↦ R[w].obj unit(point k)) h) ≫ z) =
      supportedClassPullbackFromPoint ℓ T sy z := by
  subst y
  simp only [eqToHom_refl, Category.id_comp]

end PointPullback

section Curve

variable [IsAlgClosed k] {S X : Over (Spec (.of k))}
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [SmoothOfRelativeDimension 1 S.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (p : X ⟶ S) [SmoothOfRelativeDimension 1 p.left] (τ : S ⟶ X)

local notation "P" => pullback p p
local notation "q" => pullback.snd p p
local notation "δ" => pullback.diagonal p

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem sectionCoincidenceLocalTermProportional_atRationalPoint (hτ : τ ≫ p = 𝟙 S)
    (θ : L[τ].obj (E[p].obj unit(S)) ≅ dualizingComplex' ℓ S) (x : RationalPoint S) :
    ∃ c : End unit(point k),
      ∀ (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S) (F : Over (Spec (.of k)))
        [LocallyOfFiniteType F.hom] [QuasiCompact F.hom] [IsSeparated F.hom]
        (i₁ i₂ : F ⟶ S) (sq : IsPullback i₁ i₂ σ τ)
        (B : Over (Spec (.of k))) [QuasiCompact B.hom] [IsProper B.hom]
        (j : B ⟶ F) [IsOpenImmersion j.left] [IsClosedImmersion j.left]
        (b : B.left), (∀ b' : B.left, b' = b) →
        i₁.left (j.left b) = x.left (IsLocalRing.closedPoint k) →
        (coincidenceSection (ℓ := ℓ) p hσ sq θ.hom).localTerm j =
          (Module.length (B.left.presheaf.stalk b) (B.left.presheaf.stalk b)).toNat • c := by
  have : Smooth p.left := SmoothOfRelativeDimension.smooth (n := 1) p.left
  obtain ⟨U, hU, d, hd, sd⟩ := exists_relativeDiagonal_chart p
    ((x ≫ τ).left (IsLocalRing.closedPoint k))
  obtain ⟨W₀, hxW₀, t₀, x₀, ht₀, hx₀, st₀⟩ := exists_rationalPoint_affineLineChart x
  let u := opensOverι U.1
  let I := opensOver ((δ).left ⁻¹ᵁ U.1)
  let i := opensOverRestrict δ U.1
  let e := opensOverι ((δ).left ⁻¹ᵁ U.1)
  let sI : IsPullback e i δ u := (isPullback_opensOverRestrict δ U.1).flip
  let eP : C[P] ≅ E[q].obj unit(X) :=
    boundedConstructibleUpperStarTateTwistIso ℓ (toPoint P) 1 2 ≪≫ asIso (smoothPurityMap ℓ q 1)
  let zδ : R[δ].obj unit(X) ⟶ C[P] :=
    (J[δ].homEquiv unit(X) (E[q].obj unit(X))).symm
      (sectionClass ℓ q δ (pullback.diagonal_snd p)) ≫ eP.inv
  have hzδ : (J[δ].homEquiv unit(X) (E[q].obj unit(X))) (zδ ≫ eP.hom) =
      sectionClass ℓ q δ (pullback.diagonal_snd p) := by
    simp only [zδ, Category.assoc, Iso.inv_hom_id, Category.comp_id, Equiv.apply_symm_apply]
  let zA := affineLineOriginSupportedClass (k := k) ℓ
  set zI := supportedClassPullbackFromPoint ℓ T sI zδ with hzI
  set zD := supportedClassPullbackFromPoint ℓ T sd zA with hzD
  have : IsClosedImmersion i.left := MorphismProperty.of_isPullback sI.overLeft inferInstance
  have : Smooth d.left := hd
  have := isIso_upperShriekBaseChange_of_closed_of_smooth ℓ sd C[A]
  have := isIso_affineLineOriginSupportedClass_adjoint (k := k) ℓ
  have : IsIso ((J[i].homEquiv unit(I) C[opensOver U.1]) zD) :=
    isIso_homEquiv_supportedClassPullbackFromPoint ℓ sd T zA
  obtain ⟨μ, hμ⟩ := exists_map_unitEnd_comp_eq_of_isIso_adjoint ℓ zI zD
  have hxI : Set.range (x ≫ τ).left.base ⊆ (δ).left ⁻¹ᵁ U.1 := by
    rintro _ ⟨y, rfl⟩
    have : Subsingleton (point k).left := inferInstanceAs (Subsingleton (Spec (.of k)))
    rw [Subsingleton.elim y (IsLocalRing.closedPoint k)]
    exact hU
  let xI := opensOverLift ((δ).left ⁻¹ᵁ U.1) (x ≫ τ) hxI
  let μx := upperStarUnitEnd ℓ xI μ
  let v₀ := opensOverι W₀.1
  have : Mono v₀ := (Over.forget (Spec (.of k))).mono_of_mono_map
    (show Mono W₀.1.ι by infer_instance)
  let s₀ : IsPullback (𝟙 (point k)) x₀ x v₀ :=
    IsPullback.of_horiz_isIso_mono ⟨by simpa only [Category.id_comp] using hx₀.symm⟩
  let zred := affineLineReducedSupportedClass (k := k) ℓ
  obtain ⟨zx, hzx⟩ := (supportedClassPullbackFromPoint_bijective_of_open ℓ s₀ T).surjective
    (supportedClassPullbackFromPoint ℓ T st₀ zred)
  set ζx := R[x].map μx ≫ zx with hζx
  let ψτ := coincidenceCoefficientFromPoint ℓ p hτ τ eP.hom
  refine ⟨(borelMooreOfSupportedTranspose ℓ x ((ζx ≫ ψτ) ≫ θ.hom)).integral, ?_⟩
  intro σ hσ F _ _ _ i₁ i₂ sq B _ _ j _ _ b hb hbx
  have : IsClosedImmersion i₂.left := isClosedImmersion_coincidence_snd hσ sq
  obtain ⟨r, _⟩ := exists_surjective_rationalPoint_of_unique B b hb
  have : IsClosedImmersion r.left := isClosedImmersion_of_comp_eq_id B.hom r.left (Over.w r)
  have : IsProper r.left := inferInstance
  have h₁₂ := coincidence_projections_eq hσ hτ sq
  have hr₁ : r ≫ (j ≫ i₁) = x := by
    apply CondensedRing.rationalPoint_ext
    simpa only [Over.comp_left, Scheme.Hom.comp_apply, hb (r.left (IsLocalRing.closedPoint k))] using hbx
  have hr₂ : r ≫ (j ≫ i₂) = x := by simpa only [← h₁₂] using hr₁
  have hxστ : x ≫ σ = x ≫ τ := calc
    x ≫ σ = (r ≫ j) ≫ (i₁ ≫ σ) := by rw [← hr₁]; simp only [Category.assoc]
    _ = (r ≫ j) ≫ (i₂ ≫ τ) := by rw [sq.w]
    _ = x ≫ τ := by rw [← hr₂]; simp only [Category.assoc]
  let g := τ ≫ sectionToRelativeSquare p σ hσ
  let ss := sq.paste_horiz (isPullback_section_diagonal p σ hσ)
  have hxg : g.left (x.left (IsLocalRing.closedPoint k)) ∈ U.1 := by
    have he : x ≫ g = (x ≫ τ) ≫ δ := by
      apply pullback.hom_ext
      · simp [g]
      · simp only [g, Category.assoc, sectionToRelativeSquare_snd, pullback.diagonal_snd,
          Category.comp_id]
        rw [reassoc_of% hτ]
        exact hxστ
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, he, Over.comp_left, Scheme.Hom.comp_apply]
    exact hU
  let N := W₀.1 ⊓ (g.left ⁻¹ᵁ U.1)
  have hN : i₂.left (j.left b) ∈ N := by
    rw [← h₁₂, hbx]
    exact ⟨hxW₀, hxg⟩
  obtain ⟨W, hW, hWN, hxW, a', sa'⟩ :=
    exists_isAffineOpen_pullback_singlePointComponent j.left i₂.left b hb N hN
  let v := opensOverι W
  let a : B ⟶ opensOver W := Over.homMk a' (by
    change a' ≫ W.ι ≫ S.hom = B.hom
    rw [← Category.assoc, ← sa'.w, Category.assoc, Over.w i₂, Over.w j])
  have sa : IsPullback j a i₂ v := IsPullback.of_map_of_faithful (Over.forget _) sa'
  have : IsAffine (opensOver W).left := hW
  have : SmoothOfRelativeDimension 1 (opensOver W).hom :=
    smoothOfRelativeDimension_comp (n := 0) (m := 1) W.ι S.hom
  let vW₀ := opensOverHomOfLE (show W ≤ W₀.1 from hWN.trans inf_le_left)
  have hvW₀ : vW₀ ≫ v₀ = v := opensOverHomOfLE_ι _
  let t := vW₀ ≫ t₀
  let w := opensOverLift U.1 (v ≫ g) (by
    rintro _ ⟨z, rfl⟩
    exact (hWN z.2).2)
  have hw : w ≫ u = v ≫ g := opensOverLift_ι _ _ _
  let f := w ≫ d
  have ssW : IsPullback (j ≫ (i₁ ≫ σ)) a δ (w ≫ u) := by
    rw [hw]
    exact sa.paste_horiz ss
  let rW := sI.lift (j ≫ (i₁ ≫ σ)) (a ≫ w) (by rw [ssW.w, Category.assoc])
  have srW : IsPullback rW a i w := ssW.of_right' sI
  have hrW : rW ≫ e = j ≫ (i₁ ≫ σ) := sI.lift_fst _ _ _
  have hrI : r ≫ rW = xI := by
    have : Mono e := (Over.forget (Spec (.of k))).mono_of_mono_map
      (show Mono ((δ).left ⁻¹ᵁ U.1).ι by infer_instance)
    apply (cancel_mono e).mp
    calc
      (r ≫ rW) ≫ e = (r ≫ (j ≫ i₁)) ≫ σ := by rw [Category.assoc, hrW]; simp only [Category.assoc]
      _ = x ≫ τ := by rw [hr₁, hxστ]
      _ = xI ≫ e := (opensOverLift_ι _ _ _).symm
  have hxf : (r ≫ a) ≫ vW₀ = x₀ := by
    rw [← cancel_mono v₀, Category.assoc, hvW₀, Category.assoc, ← sa.w, hr₂]
    exact hx₀.symm
  have : Mono vW₀ := (Over.forget (Spec (.of k))).mono_of_mono_map
    (show Mono (S.left.homOfLE (show W ≤ W₀.1 from hWN.trans inf_le_left)) by infer_instance)
  let sxW : IsPullback (𝟙 (point k)) (r ≫ a) x₀ vW₀ :=
    IsPullback.of_horiz_isIso_mono ⟨by simpa only [Category.id_comp] using hxf.symm⟩
  have st : IsPullback (𝟙 (point k)) (r ≫ a) o t := by
    simpa only [Category.id_comp] using sxW.paste_horiz st₀
  have sf : IsPullback (toPoint B) a o f := by
    simpa only [comp_toPoint] using srW.paste_horiz sd
  obtain ⟨V, aV, saV, unitV, m, huV, hm, hlen, hfV, sPow⟩ :=
    exists_affineOpen_factor_coincidence_coordinate r b hb sf st
  let vV := opensOverι V.1
  let v' := vV ≫ v
  let t' := vV ≫ t
  let sa' : IsPullback j aV i₂ v' := by
    simpa only [Category.id_comp] using saV.paste_horiz sa
  let vV₀ := vV ≫ vW₀
  have hvV₀ : vV₀ ≫ v₀ = v' := by rw [Category.assoc, hvW₀]
  have ht' : vV₀ ≫ t₀ = t' := Category.assoc _ _ _
  have hxV : (r ≫ aV) ≫ vV₀ = x₀ := by
    rw [← Category.assoc, Category.assoc r, ← saV.w, Category.id_comp, hxf]
  have : Mono vV₀ := inferInstanceAs (Mono (vV ≫ vW₀))
  let sxV : IsPullback (𝟙 (point k)) (r ≫ aV) x₀ vV₀ :=
    IsPullback.of_horiz_isIso_mono ⟨by simpa only [Category.id_comp] using hxV.symm⟩
  have st' : IsPullback (𝟙 (point k)) (r ≫ aV) o t' := by
    simpa only [Category.id_comp, ht'] using sxV.paste_horiz st₀
  let sf' : IsPullback (toPoint B) aV o (vV ≫ f) := by
    simpa only [Category.id_comp] using saV.paste_horiz sf
  let sprod : IsPullback (toPoint B) aV o
      (affineLineFunction (opensOver V.1) (unitV * (t'.left.appTop coord) ^ m)) := hfV ▸ sf'
  obtain ⟨bPow, sbPow⟩ := exists_isPullback_polynomialPower t' m sPow
  have hpow := supportedClassPullbackFromPoint_affineLine_power ℓ hm r sPow st' sbPow
  have : Mono j := (Over.forget (Spec (.of k))).mono_of_mono_map (show Mono j.left by infer_instance)
  let sj : IsPullback (𝟙 B) (𝟙 B) j j := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  let sB : IsPullback (𝟙 B) aV (j ≫ i₂) v' := by
    simpa only [Category.id_comp] using sj.paste_vert sa'
  let sr := (IsPullback.of_id_fst (f := r)).paste_vert sB
  let sX : IsPullback (𝟙 (point k)) (r ≫ aV) x v' := by
    simpa only [Category.id_comp, hvV₀] using sxV.paste_horiz s₀
  set ζ := eqToHom (congrArg (fun y : RationalPoint S ↦ R[y].obj unit(point k)) hr₂) ≫ ζx
    with hζdef
  have hzred : supportedClassPullbackFromPoint ℓ T sX zx =
      supportedClassPullbackFromPoint ℓ T st' zred := calc
    _ = supportedClassPullbackFromPoint ℓ T (sxV.paste_horiz s₀) zx :=
      supportedClassPullbackFromPoint_congr ℓ T _ _ (Category.id_comp _).symm hvV₀.symm zx
    _ = supportedClassPullbackFromPoint ℓ T (sxV.paste_horiz st₀) zred := by
      rw [← supportedClassPullbackFromPoint_paste ℓ T sxV s₀, hzx,
        supportedClassPullbackFromPoint_paste]
    _ = _ := supportedClassPullbackFromPoint_congr ℓ T _ _ (Category.id_comp _) ht' zred
  have hζ : supportedClassPullbackFromPoint ℓ T sr ζ =
      R[r ≫ aV].map μx ≫ supportedClassPullbackFromPoint ℓ T st' zred := by
    rw [hζdef, supportedClassPullbackFromPoint_cast_point ℓ hr₂ sr sX, hζx,
      supportedClassPullbackFromPoint_precomp_map, upperStarUnitEnd_id, hzred]
  set zσ := supportedClassPullbackFromPoint ℓ T ss zδ with hzσ
  let sVI : IsPullback rW aV i (vV ≫ w) := by
    simpa only [Category.id_comp] using saV.paste_horiz srW
  have hσV : supportedClassPullbackFromPoint ℓ T sa' zσ =
      supportedClassPullbackFromPoint ℓ T sVI zI := by
    rw [hzσ, hzI, supportedClassPullbackFromPoint_paste, supportedClassPullbackFromPoint_paste]
    exact supportedClassPullbackFromPoint_congr ℓ T _ _ hrW.symm
      (by simp only [v', g, Category.assoc, hw]) zδ
  have hfσ : supportedClassPullbackFromPoint ℓ T sa' zσ =
      R[aV].map (upperStarUnitEnd ℓ rW μ) ≫ supportedClassPullbackFromPoint ℓ T sprod zA := by
    rw [hσV, hμ, supportedClassPullbackFromPoint_precomp_map, hzD,
      supportedClassPullbackFromPoint_paste]
    rw [supportedClassPullbackFromPoint_congr ℓ T _ sprod (comp_toPoint rW)
      ((Category.assoc vV w d).trans hfV) zA]
  have hscalar : upperStarUnitEnd ℓ r (upperStarUnitEnd ℓ rW μ) = μx :=
    (upperStarUnitEnd_comp ℓ r rW μ).trans (congrArg (fun f ↦ upperStarUnitEnd ℓ f μ) hrI)
  have hV : supportedClassPullbackFromPoint ℓ T sa' zσ = properSupportComparison ℓ r aV ≫
      (m • supportedClassPullbackFromPoint ℓ T sr ζ) := by
    rw [hfσ, ← supportedClassPullbackFromPoint_mul_isUnit ℓ huV sPow sprod T
        (asIso ((J[o].homEquiv unit(point k) C[A]) zA)) zA,
      hpow, ← Category.assoc, map_comp_properSupportComparison, Category.assoc, hscalar,
      Preadditive.comp_nsmul, hζ]
  have hS : restrictSupportedClass ℓ j i₂ zσ = properSupportComparison ℓ r (j ≫ i₂) ≫ (m • ζ) := by
    have : IsOpenImmersion v'.left :=
      inferInstanceAs (IsOpenImmersion ((opensOverι V.1).left ≫ (opensOverι W).left))
    apply restrictSupportedClass_eq_nsmul_of_open ℓ sa' sB r zσ ζ m
    rw [← cancel_mono (upperStarFromPointIso ℓ T v').hom, Category.assoc,
      Preadditive.nsmul_comp, ← supportedClassPullbackFromPoint_apply,
      ← supportedClassPullbackFromPoint_apply]
    exact hV
  let ψσ := coincidenceCoefficientFromPoint ℓ p hσ τ eP.hom
  have hψ := upperStar_map_coincidenceCoefficientFromPoint_eq ℓ p hσ hτ x hxστ eP.hom
  have hDual : IsDualizable C[S] := (isDualizable_boundedConstructibleTateTwist_shift ℓ (X := S) 1 2).of_iso
    (boundedConstructibleUpperStarTateTwistIso ℓ (toPoint S) 1 2).symm
  have hψ' : ζx ≫ ψσ = ζx ≫ ψτ := by
    apply (J[x].homEquiv unit(point k) (L[τ].obj (E[p].obj unit(S)))).injective
    simp only [Adjunction.homEquiv_naturality_right]
    rw [upperShriek_map_eq_of_upperStar_map_eq ℓ x hDual hψ]
  let z := (J[i₂].homEquiv unit(F) (L[τ].obj (E[p].obj unit(S)))).symm
    (coincidenceClass (ℓ := ℓ) p hσ sq)
  have hz : z = zσ ≫ ψσ := coincidenceClass_transpose_pullback_diagonal ℓ p hσ sq eP.hom zδ hzδ
  have hres : restrictSupportedClass ℓ j i₂ z = properSupportComparison ℓ r (j ≫ i₂) ≫
      (m • (eqToHom (congrArg (fun y : RationalPoint S ↦ R[y].obj unit(point k)) hr₂) ≫
        (ζx ≫ ψτ))) := by
    rw [hz, show restrictSupportedClass ℓ j i₂ (zσ ≫ ψσ) =
      restrictSupportedClass ℓ j i₂ zσ ≫ ψσ by simp only [restrictSupportedClass, Category.assoc],
      hS, Category.assoc, Preadditive.nsmul_comp, hζdef, Category.assoc, hψ']
  have hSection : borelMooreOfSupportedTranspose ℓ i₂ (z ≫ θ.hom) =
      coincidenceSection (ℓ := ℓ) p hσ sq θ.hom := by
    simp only [borelMooreOfSupportedTranspose, z, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply, coincidenceSection, Category.assoc]
  rw [← hSection, hlen, ENat.toNat_natCast]
  exact localTerm_eq_nsmul_of_restrictSupportedClass ℓ j i₂ r hr₂ θ.hom z (ζx ≫ ψτ) m hres

end Curve

set_option backward.isDefEq.respectTransparency false in
/-- The local term at an isolated coincidence point is its local length times a factor
independent of the moving section. -/
theorem sectionCoincidenceLocalTermProportional : SectionCoincidenceLocalTermProportionalStatement.{u} := by
  intro ℓ _ k _ _ _ _ S _ _ _ _ X _ _ _ p _ τ hτ θ x
  by_cases hx : IsClosed ({x} : Set S.left)
  · let r : RationalPoint S := Over.homMk (pointOfClosedPoint S.hom x hx) (pointOfClosedPoint_comp _ _ _)
    have hr : r.left (IsLocalRing.closedPoint k) = x := pointOfClosedPoint_apply S.hom x hx _
    simpa only [hr] using sectionCoincidenceLocalTermProportional_atRationalPoint ℓ p τ hτ θ r
  · refine ⟨0, ?_⟩
    intro σ hσ F _ _ _ i₁ i₂ sq B _ _ j _ _ b hb hbx
    have : IsClosedImmersion i₂.left := isClosedImmersion_coincidence_snd hσ sq
    have h := isClosed_singleton_image_of_unique (j.left ≫ i₂.left) b hb
    rw [Scheme.Hom.comp_apply, ← coincidence_projections_eq hσ hτ sq, hbx] at h
    exact (hx h).elim

end Langlands.Henniart.Laumon
