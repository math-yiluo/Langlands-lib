import Langlands.GroupScheme.Torus.ToricLineBundleChart
import Langlands.GroupScheme.FieldSmoothGroupAmple
import Langlands.AlgebraicGeometry.Picard.AmpleFiniteAffineOpen
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks
import Langlands.AbelianScheme.Multiplication

/-! # Fibre comparisons along a split torus -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
open Langlands.Scheme.Modules Langlands.SchemeModule Langlands.AlgebraicGeometry.Picard

namespace Langlands.GroupScheme.ToricPairing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

section Product

variable {S : Scheme.{u}} {X : Over S}

/-- The actual self-product over the base. -/
abbrev square (X : Over S) : Scheme.{u} := pullback X.hom X.hom

/-- Two points considered as a point of the actual self-product. -/
abbrev point {U : Over S} (a b : U ⟶ X) : U.left ⟶ square X :=
  pullback.lift a.left b.left (a.w.trans b.w.symm)

/-- Apply an endomorphism to the first coordinate of the self-product. -/
def mapFirst (m : X ⟶ X) : square X ⟶ square X :=
  pullback.lift (pullback.fst X.hom X.hom ≫ m.left) (pullback.snd X.hom X.hom)
    (by rw [Category.assoc, m.w, pullback.condition])

/-- Apply an endomorphism to the second coordinate of the self-product. -/
def mapSecond (m : X ⟶ X) : square X ⟶ square X :=
  pullback.lift (pullback.fst X.hom X.hom) (pullback.snd X.hom X.hom ≫ m.left)
    (by rw [Category.assoc, m.w, pullback.condition])

@[simp]
lemma point_mapFirst {U : Over S} (a b : U ⟶ X) (m : X ⟶ X) :
    point a b ≫ mapFirst m = point (a ≫ m) b := by
  apply pullback.hom_ext <;> simp [mapFirst, Category.assoc, Over.comp_left]

@[simp]
lemma point_mapSecond {U : Over S} (a b : U ⟶ X) (m : X ⟶ X) :
    point a b ≫ mapSecond m = point a (b ≫ m) := by
  apply pullback.hom_ext <;> simp [mapSecond, Category.assoc, Over.comp_left]

variable (G : GroupScheme S)

/-- The unit as a point over the base. -/
abbrev unitPoint : Over.mk (𝟙 S) ⟶ G.X := 1

/-- The first coordinate is the unit along this axis. -/
def unitFirst : G.X.left ⟶ square G.X :=
  pullback.lift (G.X.hom ≫ (unitPoint G).left) (𝟙 _)
    (by rw [Category.assoc, (unitPoint G).w]; simp)

/-- The second coordinate is the unit along this axis. -/
def unitSecond : G.X.left ⟶ square G.X :=
  pullback.lift (𝟙 _) (G.X.hom ≫ (unitPoint G).left)
    (by rw [Category.assoc, (unitPoint G).w]; simp)

@[simp]
lemma comp_unitFirst (a : Over.mk (𝟙 S) ⟶ G.X) :
    a.left ≫ unitFirst G = point (unitPoint G) a := by
  apply pullback.hom_ext <;> simp [unitFirst, Category.assoc]

@[simp]
lemma comp_unitSecond (a : Over.mk (𝟙 S) ⟶ G.X) :
    a.left ≫ unitSecond G = point a (unitPoint G) := by
  apply pullback.hom_ext <;> simp [unitSecond, Category.assoc]

end Product

section SplitTorus

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (J : GroupScheme (Spec (CommRingCat.of k)))
variable [Smooth J.X.hom] [IsSeparated J.X.hom] [QuasiCompact J.X.hom]

local notation "pb" => Scheme.Modules.pullback

/-- The two comparison isomorphisms between the unit-parameter fibres agree when the
other point comes from a split torus and the bundle is trivial on the second-unit axis. -/
theorem compareFibres_eq_of_torus (I : Type u) [Finite I]
    {T : GroupScheme (Spec (CommRingCat.of k))}
    (E : (Diagonalizable.groupScheme (CommRingCat.of k) (I → ℤ)).toGrp ≅ T)
    (t : T ⟶ J)
    (m : J.X ⟶ J.X) (mT : T.X ⟶ T.X) (mD : _ ⟶ (Diagonalizable.groupScheme
      (CommRingCat.of k) (I → ℤ)).X)
    (hMT : mT ≫ t.hom.hom = t.hom.hom ≫ m)
    (hMD : mD ≫ E.hom.hom.hom = E.hom.hom.hom ≫ mT)
    (hm : unitPoint J ≫ m = unitPoint J)
    (hmD : unitPoint (Diagonalizable.groupScheme (CommRingCat.of k) (I → ℤ)).toGrp ≫ mD =
      unitPoint (Diagonalizable.groupScheme (CommRingCat.of k) (I → ℤ)).toGrp)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T.X)
    (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ J.X)
    (hz : z ≫ mT = unitPoint T) (hy : y ≫ m = unitPoint J)
    [IsIntegral J.X.left] (B : LineBundle (square J.X))
    (F₀ : (pb (unitSecond J)).obj B.obj ≅ structureModule J.X.left)
    (C : (pb (mapSecond m)).obj B.obj ≅ (pb (mapFirst m)).obj B.obj) :
    let x := z ≫ t.hom.hom
    let e := unitPoint J
    let hx : x ≫ m = e := by rw [Category.assoc, ← hMT, ← Category.assoc, hz]; simp [e]
    compareFibres C (point y e) (point y x)
      (by rw [point_mapSecond, hm]) (by rw [point_mapSecond, hx])
      (by rw [point_mapFirst, hy]) (by rw [point_mapFirst, hy]) =
    compareFibres C (point e e) (point e x)
      (by rw [point_mapSecond, hm]) (by rw [point_mapSecond, hx])
      (by rw [point_mapFirst, hm]) (by rw [point_mapFirst, hm]) := by
  dsimp only
  let S := Spec (CommRingCat.of k)
  let s : S := IsLocalRing.closedPoint k
  have : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let e := unitPoint J
  let D := (Diagonalizable.groupScheme (CommRingCat.of k) (I → ℤ)).toGrp
  let eD := unitPoint D
  let tD := E.hom ≫ t
  let zD := z ≫ E.inv.hom.hom
  let x := z ≫ t.hom.hom
  have hTD : mD ≫ tD.hom.hom = tD.hom.hom ≫ m := by
    change mD ≫ (E.hom.hom.hom ≫ t.hom.hom) = (E.hom.hom.hom ≫ t.hom.hom) ≫ m
    rw [← Category.assoc, hMD, Category.assoc, hMT, Category.assoc]
  have heD : eD ≫ tD.hom.hom = e := MonObj.one_comp _
  have hzD : zD ≫ tD.hom.hom = x := by
    change (z ≫ E.inv.hom.hom) ≫ (E.hom.hom.hom ≫ t.hom.hom) = _
    have he := congrArg (fun f : T ⟶ T => f.hom.hom) E.inv_hom_id
    change E.inv.hom.hom ≫ E.hom.hom.hom = 𝟙 T.X at he
    rw [Category.assoc, ← Category.assoc E.inv.hom.hom, he, Category.id_comp]
  have hzm : zD ≫ mD = eD := by
    have he : IsIso E.hom.hom.hom := ((Grp.forget _).mapIso E).isIso_hom
    apply (cancel_mono E.hom.hom.hom).mp
    rw [Category.assoc, hMD, ← Category.assoc]
    have h : zD ≫ E.hom.hom.hom = z := by
      change (z ≫ E.inv.hom.hom) ≫ E.hom.hom.hom = _
      have he' := congrArg (fun f : T ⟶ T => f.hom.hom) E.inv_hom_id
      change E.inv.hom.hom ≫ E.hom.hom.hom = 𝟙 T.X at he'
      rw [Category.assoc, he', Category.comp_id]
    rw [h, hz]
    exact (MonObj.one_comp _).symm
  obtain ⟨U₀, hU₀, he₀, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : J.X.left.Opens)) (x := e.left s) (by trivial)
  let V := m.left ⁻¹ᵁ U₀
  let A : Set J.X.left := {e.left s, y.left s}
  have hyS : y.left ≫ m.left = e.left := congrArg Over.Hom.left hy
  have heS : e.left ≫ m.left = e.left := congrArg Over.Hom.left hm
  have hAV : A ⊆ V := by
    intro a ha
    rcases (show a = e.left s ∨ a = y.left s by simpa [A] using ha) with rfl | rfl
    · change m.left (e.left s) ∈ U₀
      exact (congrArg (fun f : S ⟶ J.X.left => f s) heS).symm ▸ he₀
    · change m.left (y.left s) ∈ U₀
      exact (congrArg (fun f : S ⟶ J.X.left => f s) hyS).symm ▸ he₀
  obtain ⟨L, hL⟩ := exists_isAmple_of_smooth_of_isSepClosed k J
  obtain ⟨U, hU, hAU, hUV⟩ := exists_isAffineOpen_of_finite_of_ample J.X.left L hL A V
    ((Set.finite_singleton _).insert _) hAV
  let R := Γ(J.X.left, U)
  let R₀ := Γ(J.X.left, U₀)
  let i := hU.fromSpec
  let i₀ := hU₀.fromSpec
  let p := i ≫ J.X.hom
  let p₀ := i₀ ≫ J.X.hom
  have hi : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have hi₀ : IsOpenImmersion i₀ := inferInstanceAs (IsOpenImmersion hU₀.fromSpec)
  have hre : Set.range e.left ⊆ Set.range i := by
    rw [hU.range_fromSpec]
    rintro a ⟨b, rfl⟩
    change S at b
    rw [show b = s from Subsingleton.elim b s]
    exact hAU (Set.mem_insert _ _)
  have hry : Set.range y.left ⊆ Set.range i := by
    rw [hU.range_fromSpec]
    rintro a ⟨b, rfl⟩
    change S at b
    rw [show b = s from Subsingleton.elim b s]
    exact hAU (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hre₀ : Set.range e.left ⊆ Set.range i₀ := by
    rw [hU₀.range_fromSpec]
    rintro a ⟨b, rfl⟩
    change S at b
    rw [show b = s from Subsingleton.elim b s]
    exact he₀
  let eU := IsOpenImmersion.lift i e.left hre
  let yU := IsOpenImmersion.lift i y.left hry
  let eU₀ := IsOpenImmersion.lift i₀ e.left hre₀
  have heU : eU ≫ i = e.left := IsOpenImmersion.lift_fac _ _ _
  have hyU : yU ≫ i = y.left := IsOpenImmersion.lift_fac _ _ _
  have heU₀ : eU₀ ≫ i₀ = e.left := IsOpenImmersion.lift_fac _ _ _
  have hrm : Set.range (i ≫ m.left) ⊆ Set.range i₀ := by
    rw [hU₀.range_fromSpec]
    rintro a ⟨b, rfl⟩
    have hb : i b ∈ (U : Set J.X.left) := by
      rw [← hU.range_fromSpec]
      exact ⟨b, rfl⟩
    exact hUV hb
  let mU := IsOpenImmersion.lift i₀ (i ≫ m.left) hrm
  have hmU : mU ≫ i₀ = i ≫ m.left := IsOpenImmersion.lift_fac _ _ _
  have hmUp : mU ≫ p₀ = p := by
    change mU ≫ i₀ ≫ J.X.hom = i ≫ J.X.hom
    rw [← Category.assoc, hmU, Category.assoc, m.w]
  have heUm : eU ≫ mU = eU₀ := by
    apply (cancel_mono i₀).mp
    rw [Category.assoc, hmU, ← Category.assoc, heU, heS, heU₀]
  have hyUm : yU ≫ mU = eU₀ := by
    apply (cancel_mono i₀).mp
    rw [Category.assoc, hmU, ← Category.assoc, hyU, hyS, heU₀]
  have hpe : eU ≫ p = 𝟙 S := by rw [← Category.assoc, heU]; exact e.w
  have hpy : yU ≫ p = 𝟙 S := by rw [← Category.assoc, hyU]; exact y.w
  have : Nonempty U := ⟨⟨e.left s, hAU (Set.mem_insert _ _)⟩⟩
  have : Nonempty U₀ := ⟨⟨e.left s, he₀⟩⟩
  have : IsDomain R := IsIntegral.component_integral U
  have : IsDomain R₀ := IsIntegral.component_integral U₀
  have : Smooth p := inferInstanceAs (Smooth (i ≫ J.X.hom))
  have : Smooth p₀ := inferInstanceAs (Smooth (i₀ ≫ J.X.hom))
  let Y := ToricLineBundleChart.chart I p
  let Y₀ := ToricLineBundleChart.chart I p₀
  let chartMap {R' : CommRingCat.{u}} (p' : Spec R' ⟶ S) (i' : Spec R' ⟶ J.X.left)
      (hi' : i' ≫ J.X.hom = p') : ToricLineBundleChart.chart I p' ⟶ square J.X :=
    pullback.lift (pullback.snd D.X.hom p' ≫ i')
      (pullback.fst D.X.hom p' ≫ tD.hom.hom.left)
      (by rw [Category.assoc, Category.assoc, hi', tD.hom.hom.w, pullback.condition])
  let j := chartMap p i rfl
  let j₀ := chartMap p₀ i₀ rfl
  have hframe {R' : CommRingCat.{u}} [IsDomain R'] (i' : Spec R' ⟶ J.X.left)
      [Smooth (i' ≫ J.X.hom)] :
      Nonempty ((pb (chartMap (i' ≫ J.X.hom) i' rfl)).obj B.obj ≅
        structureModule (ToricLineBundleChart.chart I (i' ≫ J.X.hom))) := by
    let p' := i' ≫ J.X.hom
    let l := chartMap p' i' rfl
    let u := ToricLineBundleChart.unitSection I p'
    have hh : u ≫ l = i' ≫ unitSecond J := by
      apply pullback.hom_ext
      · rw [Category.assoc, show l ≫ pullback.fst J.X.hom J.X.hom =
          pullback.snd D.X.hom p' ≫ i' from pullback.lift_fst _ _ _,
          ← Category.assoc, show u ≫ pullback.snd D.X.hom p' = 𝟙 _ from pullback.lift_snd _ _ _,
          Category.id_comp, Category.assoc]
        simp [unitSecond]
      · rw [Category.assoc, show l ≫ pullback.snd J.X.hom J.X.hom =
          pullback.fst D.X.hom p' ≫ tD.hom.hom.left from pullback.lift_snd _ _ _,
          ← Category.assoc, show u ≫ pullback.fst D.X.hom p' =
            (1 : Over.mk p' ⟶ D.X).left from pullback.lift_fst _ _ _,
          Category.assoc, show unitSecond J ≫ pullback.snd J.X.hom J.X.hom =
            J.X.hom ≫ (unitPoint J).left from pullback.lift_snd _ _ _]
        have h := congrArg (fun f : Over.mk p' ⟶ J.X => f.left) (MonObj.one_comp tD.hom.hom)
        exact h
    apply ToricLineBundleChart.nonempty_frame_of_unitSection I p' ((LineBundle.pullback l).obj B)
    exact ⟨compIso u l _ hh B.obj ≪≫ evaluateFrame i' rfl F₀⟩
  obtain ⟨F⟩ := hframe i
  obtain ⟨F'⟩ := hframe i₀
  let d₀ : Y ⟶ Y := pullback.lift (pullback.fst D.X.hom p ≫ mD.left) (pullback.snd D.X.hom p)
    (by rw [Category.assoc, mD.w, pullback.condition])
  let d₁ : Y ⟶ Y₀ := pullback.lift (pullback.fst D.X.hom p) (pullback.snd D.X.hom p ≫ mU)
    (by rw [Category.assoc, hmUp, pullback.condition])
  have hd₀₁ : d₀ ≫ pullback.fst D.X.hom p = pullback.fst D.X.hom p ≫ mD.left :=
    pullback.lift_fst _ _ _
  have hd₀₂ : d₀ ≫ pullback.snd D.X.hom p = pullback.snd D.X.hom p :=
    pullback.lift_snd _ _ _
  have hd₁₁ : d₁ ≫ pullback.fst D.X.hom p₀ = pullback.fst D.X.hom p :=
    pullback.lift_fst _ _ _
  have hd₁₂ : d₁ ≫ pullback.snd D.X.hom p₀ = pullback.snd D.X.hom p ≫ mU :=
    pullback.lift_snd _ _ _
  have hj₀ : j ≫ mapSecond m = d₀ ≫ j := by
    have h : mD.left ≫ tD.hom.hom.left = tD.hom.hom.left ≫ m.left :=
      congrArg Over.Hom.left hTD
    apply pullback.hom_ext
    · simp only [Category.assoc, j, chartMap, mapSecond, pullback.lift_fst]
      rw [← Category.assoc d₀, hd₀₂]
    · simp only [Category.assoc, j, chartMap, mapSecond, pullback.lift_snd, pullback.lift_snd_assoc]
      rw [← Category.assoc d₀, hd₀₁, Category.assoc, h]
  have hj₁ : j ≫ mapFirst m = d₁ ≫ j₀ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, j, j₀, chartMap, mapFirst, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [← Category.assoc d₁, hd₁₂, Category.assoc, hmU]
    · simp only [Category.assoc, j, j₀, chartMap, mapFirst, pullback.lift_snd]
      rw [← Category.assoc d₁, hd₁₁]
  let a := ToricLineBundleChart.pair I p (𝟙 S) eD yU hpy
  let b := ToricLineBundleChart.pair I p (𝟙 S) zD yU hpy
  let c := ToricLineBundleChart.pair I p (𝟙 S) eD eU hpe
  let d := ToricLineBundleChart.pair I p (𝟙 S) zD eU hpe
  have pair_fst (w : Over.mk (𝟙 S) ⟶ D.X) (v : S ⟶ Spec R) (hv : v ≫ p = 𝟙 S) :
      ToricLineBundleChart.pair I p (𝟙 S) w v hv ≫ pullback.fst D.X.hom p =
        w.left := pullback.lift_fst _ _ _
  have pair_snd (w : Over.mk (𝟙 S) ⟶ D.X) (v : S ⟶ Spec R) (hv : v ≫ p = 𝟙 S) :
      ToricLineBundleChart.pair I p (𝟙 S) w v hv ≫ pullback.snd D.X.hom p =
        v := pullback.lift_snd _ _ _
  have htorus : eD.left ≫ mD.left = zD.left ≫ mD.left :=
    congrArg Over.Hom.left (hmD.trans hzm.symm)
  have hab : a ≫ d₀ = b ≫ d₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hd₀₁, ← Category.assoc, Category.assoc b, hd₀₁, ← Category.assoc]
      simpa only [a, b, pair_fst] using htorus
    · change (a ≫ d₀) ≫ pullback.snd D.X.hom p = (b ≫ d₀) ≫ pullback.snd D.X.hom p
      rw [Category.assoc, Category.assoc b, hd₀₂, pair_snd, pair_snd]
  have hcd : c ≫ d₀ = d ≫ d₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hd₀₁, ← Category.assoc, Category.assoc d, hd₀₁, ← Category.assoc]
      simpa only [c, d, pair_fst] using htorus
    · change (c ≫ d₀) ≫ pullback.snd D.X.hom p = (d ≫ d₀) ≫ pullback.snd D.X.hom p
      rw [Category.assoc, Category.assoc d, hd₀₂, pair_snd, pair_snd]
  have hac : a ≫ d₁ = c ≫ d₁ := by
    apply pullback.hom_ext
    · change (a ≫ d₁) ≫ pullback.fst D.X.hom p₀ = (c ≫ d₁) ≫ pullback.fst D.X.hom p₀
      rw [Category.assoc, Category.assoc c, hd₁₁, pair_fst, pair_fst]
    · rw [Category.assoc, hd₁₂, ← Category.assoc, Category.assoc c, hd₁₂, ← Category.assoc]
      simp only [a, c, pair_snd, hyUm, heUm]
  have hbd : b ≫ d₁ = d ≫ d₁ := by
    apply pullback.hom_ext
    · change (b ≫ d₁) ≫ pullback.fst D.X.hom p₀ = (d ≫ d₁) ≫ pullback.fst D.X.hom p₀
      rw [Category.assoc, Category.assoc d, hd₁₁, pair_fst, pair_fst]
    · rw [Category.assoc, hd₁₂, ← Category.assoc, Category.assoc d, hd₁₂, ← Category.assoc]
      simp only [b, d, pair_snd, hyUm, heUm]
  have hjf : j ≫ pullback.fst J.X.hom J.X.hom = pullback.snd D.X.hom p ≫ i :=
    pullback.lift_fst _ _ _
  have hjs : j ≫ pullback.snd J.X.hom J.X.hom =
      pullback.fst D.X.hom p ≫ tD.hom.hom.left := pullback.lift_snd _ _ _
  have hpoint (w : Over.mk (𝟙 S) ⟶ D.X) (v : S ⟶ Spec R) (hv : v ≫ p = 𝟙 S)
      (q : Over.mk (𝟙 S) ⟶ J.X) (hq : v ≫ i = q.left) :
      ToricLineBundleChart.pair I p (𝟙 S) w v hv ≫ j = point q (w ≫ tD.hom.hom) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hjf, ← Category.assoc, pair_snd, pullback.lift_fst]
      exact hq
    · rw [Category.assoc, hjs, ← Category.assoc, pair_fst, pullback.lift_snd]
      rfl
  have ha : a ≫ j = point y e := by
    rw [hpoint eD yU hpy y hyU, heD]
  have hb : b ≫ j = point y x := by
    rw [hpoint zD yU hpy y hyU, hzD]
  have hc : c ≫ j = point e e := by
    rw [hpoint eD eU hpe e heU, heD]
  have hd : d ≫ j = point e x := by
    rw [hpoint zD eU hpe e heU, hzD]
  apply compareFibres_eq_of_chart_ratio C j d₀ d₁ hj₀ hj₁ F F' a b c d hab hcd hac hbd ha hb hc hd
  exact ToricLineBundleChart.unit_ratio_independent I p (𝟙 S) _ eD zD yU eU hpy hpe

end SplitTorus

end Langlands.GroupScheme.ToricPairing
