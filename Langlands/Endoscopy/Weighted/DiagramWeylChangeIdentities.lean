import Langlands.Endoscopy.Weighted.DiagramWeylQuotientProof
import Langlands.Endoscopy.Weighted.MatchingFibresCount
import Langlands.Endoscopy.Weighted.DiagramWeylChange
import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinateProof
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.GroupScheme.FiniteOrderStableTorusReduction
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # The identities of the change of diagram for any integral Weyl lifts

`DiagramWeylChange.change` proves `DiagramIntegralWeyl.Change` for every choice of
integral lifts of a geometric Weyl move. The first sections hold the general
lemmas on toral conjugation identities and on conjugation in a twisted space. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison

universe u v

namespace DiagramWeylChange

section Sections

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)

theorem sectionOver_eq {G : GroupScheme (Spec (CommRingCat.of F))}
    (g : G.affinePoints (CommAlgCat.of F K)) :
    GeometricLie.sectionOver K g = (baseChangeCoeffEquiv F K G).symm g :=
  (MulEquiv.eq_symm_apply _).mpr (DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver g)

theorem sectionOver_mul {G : GroupScheme (Spec (CommRingCat.of F))}
    (g h : G.affinePoints (CommAlgCat.of F K)) :
    GeometricLie.sectionOver K (g * h) =
      GeometricLie.sectionOver K g * GeometricLie.sectionOver K h := by
  rw [sectionOver_eq, sectionOver_eq, sectionOver_eq, map_mul]

theorem sectionOver_inv {G : GroupScheme (Spec (CommRingCat.of F))}
    (g : G.affinePoints (CommAlgCat.of F K)) :
    GeometricLie.sectionOver K g⁻¹ = (GeometricLie.sectionOver K g)⁻¹ := by
  rw [sectionOver_eq, sectionOver_eq, map_inv]

theorem sectionOver_map {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (g : G.affinePoints (CommAlgCat.of F K)) :
    GeometricLie.sectionOver K (G.affinePointsTarget f (CommAlgCat.of F K) g) =
      GeometricLie.sectionOver K g ≫ ((𝔹).map f).hom.hom := by
  rw [sectionOver_eq, sectionOver_eq, ← rationalPoints.map_apply]
  apply (baseChangeCoeffEquiv F K H).injective
  rw [MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply]

variable {M M' : GroupScheme (Spec (CommRingCat.of F))}
  {T T₀ T₁ : CommGroupScheme (Spec (CommRingCat.of F))}

theorem groupHom_hom_inv (c : (𝕋).obj T ≅ (𝕋).obj T₀) :
    CommGroupScheme.groupHom c.hom ≫ CommGroupScheme.groupHom c.inv = 𝟙 _ :=
  congrArg CommGroupScheme.groupHom c.hom_inv_id

theorem groupHom_inv_hom (c : (𝕋).obj T ≅ (𝕋).obj T₀) :
    CommGroupScheme.groupHom c.inv ≫ CommGroupScheme.groupHom c.hom = 𝟙 _ :=
  congrArg CommGroupScheme.groupHom c.inv_hom_id

/-- Conjugation identities compose. -/
theorem conjugatesTori_trans {j : T.toGrp ⟶ M} {j₀ : T₀.toGrp ⟶ M} {j₁ : T₁.toGrp ⟶ M}
    {g g' : GeometricLie.Points K M} {c : (𝕋).obj T ≅ (𝕋).obj T₀}
    {c' : (𝕋).obj T₀ ≅ (𝕋).obj T₁}
    (h : GeometricLie.ConjugatesTori K j j₀ g c) (h' : GeometricLie.ConjugatesTori K j₀ j₁ g' c') :
    GeometricLie.ConjugatesTori K j j₁ (g' * g) (c ≪≫ c') := by
  unfold GeometricLie.ConjugatesTori at *
  change CommGroupScheme.groupHom c.hom ≫ CommGroupScheme.groupHom c'.hom ≫ _ = _
  rw [h', ← Category.assoc, h, Category.assoc, ← innerIso_mul_hom, ← sectionOver_mul]

/-- Conjugation identities invert. -/
theorem conjugatesTori_symm {j : T.toGrp ⟶ M} {j₀ : T₀.toGrp ⟶ M}
    {g : GeometricLie.Points K M} {c : (𝕋).obj T ≅ (𝕋).obj T₀}
    (h : GeometricLie.ConjugatesTori K j j₀ g c) :
    GeometricLie.ConjugatesTori K j₀ j g⁻¹ c.symm := by
  unfold GeometricLie.ConjugatesTori at *
  change CommGroupScheme.groupHom c.inv ≫ _ = _
  have e : (𝔹).map j₀ = CommGroupScheme.groupHom c.inv ≫ CommGroupScheme.groupHom c.hom ≫
      (𝔹).map j₀ := by
    rw [← Category.assoc, groupHom_inv_hom, Category.id_comp]
  conv_rhs => rw [e, h, Category.assoc, Category.assoc, ← innerIso_mul_hom, ← sectionOver_mul,
    inv_mul_cancel, sectionOver_eq, map_one, innerIso_one_hom, Category.comp_id]

/-- A conjugation identity maps forward along a homomorphism. -/
theorem conjugatesTori_map {j : T.toGrp ⟶ M} {j₀ : T₀.toGrp ⟶ M}
    {g : GeometricLie.Points K M} {c : (𝕋).obj T ≅ (𝕋).obj T₀}
    (h : GeometricLie.ConjugatesTori K j j₀ g c) (f : M ⟶ M') :
    GeometricLie.ConjugatesTori K (j ≫ f) (j₀ ≫ f)
      (M.affinePointsTarget f (CommAlgCat.of F K) g) c := by
  unfold GeometricLie.ConjugatesTori at *
  dsimp only at h ⊢
  have e : CommGroupScheme.groupHom c.hom ≫ (𝔹).map (j₀ ≫ f) =
      (CommGroupScheme.groupHom c.hom ≫ (𝔹).map j₀) ≫ (𝔹).map f := by
    rw [Category.assoc]
    exact congrArg (CommGroupScheme.groupHom c.hom ≫ ·) ((𝔹).map_comp j₀ f)
  rw [e, h, Category.assoc, innerIso_hom_comp, Functor.map_comp, Category.assoc,
    sectionOver_map]

/-- Conjugation by a point of a commutative subgroup fixes that subgroup. -/
theorem conjugatesTori_self (j : T.toGrp ⟶ M) (x : affinePoints T.toGrp (CommAlgCat.of F K)) :
    GeometricLie.ConjugatesTori K j j (affinePointsTarget T.toGrp j (CommAlgCat.of F K) x)
      (Iso.refl _) := by
  unfold GeometricLie.ConjugatesTori
  dsimp only
  have hid : (((𝔹).obj T.toGrp).innerIso (GeometricLie.sectionOver K x)).hom = 𝟙 _ :=
    FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm ((𝕋).obj T) _
  have e := innerIso_hom_comp ((𝔹).map j) (GeometricLie.sectionOver K x)
  rw [hid, Category.id_comp] at e
  rw [sectionOver_map, ← e]
  exact Category.id_comp _

/-- A point whose inner automorphism fixes the base change of `w ≫ s` lies in the
image of `s`, when `s` represents the centralizer of `w ≫ s`. -/
theorem exists_of_centralizes {G : GroupScheme (Spec (CommRingCat.of F))}
    {W S : CommGroupScheme (Spec (CommRingCat.of F))} (w : W.toGrp ⟶ S.toGrp)
    (s : S.toGrp ⟶ G) (hrep : (torusCentralizer (w ≫ s)).IsRepresentedBy s)
    (L : G.affinePoints (CommAlgCat.of F K))
    (hL : (𝔹).map (w ≫ s) ≫ (((𝔹).obj G).innerIso (GeometricLie.sectionOver K L)).hom =
      (𝔹).map (w ≫ s)) :
    ∃ x, affinePointsTarget S.toGrp s (CommAlgCat.of F K) x = L := by
  have hg : GeometricLie.sectionOver K L ∈
      (torusCentralizer (T := (𝕋).obj W) ((𝔹).map (w ≫ s))).carrier (Over.mk (𝟙 _)) :=
    (mem_torusCentralizer_base_iff _ _).mpr hL
  have hrepK : (torusCentralizer (T := (𝕋).obj W) ((𝔹).map (w ≫ s))).IsRepresentedBy
      ((𝔹).map s) := by
    rw [torusCentralizer_baseChange]
    exact hrep.baseChange _
  rw [← hrepK.2, SubgroupFunctor.mem_range] at hg
  obtain ⟨y, hy⟩ := hg
  refine ⟨baseChangeCoeffEquiv F K S.toGrp y, ?_⟩
  rw [← baseChangeCoeffEquiv_map, rationalPoints.map_apply, hy, sectionOver_eq,
    MulEquiv.apply_symm_apply]

theorem ext_inv_hom (c : (𝕋).obj T ≅ (𝕋).obj T₀) (y : affinePoints T.toGrp (CommAlgCat.of F K)) :
    diagramExtensionPoints (G := T₀.toGrp) (H := T.toGrp) (CommGroupScheme.groupHom c.inv)
      (diagramExtensionPoints (G := T.toGrp) (H := T₀.toGrp)
        (CommGroupScheme.groupHom c.hom) y) = y :=
  DiagramTorsionCoordinate.ext_hom_inv c.symm y

theorem ext_injective (c : (𝕋).obj T ≅ (𝕋).obj T₀) :
    Function.Injective (diagramExtensionPoints (G := T.toGrp) (H := T₀.toGrp)
      (CommGroupScheme.groupHom c.hom)) :=
  Function.LeftInverse.injective (ext_inv_hom c)

/-- Inner automorphisms of a point and of its inverse cancel. -/
theorem innerIso_hom_inv_cancel {G : GroupScheme (Spec (CommRingCat.of F))}
    (x : GeometricLie.Points K G) :
    (((𝔹).obj G).innerIso (GeometricLie.sectionOver K x)).hom ≫
      (((𝔹).obj G).innerIso (GeometricLie.sectionOver K x⁻¹)).hom = 𝟙 _ := by
  rw [← innerIso_mul_hom, ← sectionOver_mul, inv_mul_cancel, sectionOver_eq, map_one,
    innerIso_one_hom]

/-- The point `g⁻¹ n⁻¹ g a` centralizes `w ≫ s` when `a` acts on `w ≫ s` by `act`,
`g` carries `s` to `t` through `c`, `n` acts on `t` by `v`, and `c` intertwines
`act` with `v` on the image of `w`. -/
theorem centralizes_of_chain {G : GroupScheme (Spec (CommRingCat.of F))}
    {W S T : CommGroupScheme (Spec (CommRingCat.of F))} {w : W.toGrp ⟶ S.toGrp}
    {s : S.toGrp ⟶ G} {t : T.toGrp ⟶ G} {act : (𝕋).obj W ≅ (𝕋).obj W}
    {c : (𝕋).obj S ≅ (𝕋).obj T} {v : (𝕋).obj T ≅ (𝕋).obj T}
    {a g n : GeometricLie.Points K G}
    (hA : GeometricLie.ConjugatesTori K (w ≫ s) (w ≫ s) a act)
    (hG : GeometricLie.ConjugatesTori K s t g c)
    (hN : GeometricLie.ConjugatesTori K t t n v)
    (hR : CommGroupScheme.groupHom act.hom ≫ ((𝔹).map w ≫ CommGroupScheme.groupHom c.hom) =
      ((𝔹).map w ≫ CommGroupScheme.groupHom c.hom) ≫ CommGroupScheme.groupHom v.hom) :
    (𝔹).map (w ≫ s) ≫
        (((𝔹).obj G).innerIso (GeometricLie.sectionOver K (g⁻¹ * n⁻¹ * g * a))).hom =
      (𝔹).map (w ≫ s) := by
  unfold GeometricLie.ConjugatesTori at hA hG hN
  dsimp only at hA hG hN
  rw [sectionOver_mul, sectionOver_mul, sectionOver_mul, innerIso_mul_hom, innerIso_mul_hom,
    innerIso_mul_hom]
  simp only [Category.assoc] at hR ⊢
  rw [reassoc_of% hA.symm, Functor.map_comp, Category.assoc, reassoc_of% hG.symm,
    reassoc_of% hR, reassoc_of% hN, reassoc_of% (innerIso_hom_inv_cancel n),
    reassoc_of% hG, innerIso_hom_inv_cancel, Category.comp_id]

end Sections

section Twisted

variable {G : Type*} [Group G] {X : Type*} (B : TwistedSpace G X)

theorem right_eq_left_ad (δ : X) (g : G) : B.right δ g = B.left (B.ad δ g) δ :=
  ((B.chart δ).apply_symm_apply (B.right δ g)).symm

theorem conj_left_ad (δ : X) (x z : G) :
    B.conj x (B.left z δ) = B.left (x⁻¹ * z * B.ad δ x) δ := by
  rw [TwistedSpace.conj, ← B.mul_left, B.commute, right_eq_left_ad, ← B.mul_left]

theorem conj_injective (x : G) : Function.Injective (B.conj x) := by
  intro p q h
  have e := congrArg (B.conj x⁻¹) h
  rwa [← B.conj_mul, ← B.conj_mul, mul_inv_cancel,
    MatchingFibresCount.conj_one, MatchingFibresCount.conj_one] at e

/-- Conjugation by a point fixed by `ad p` fixes `p`. -/
theorem conj_eq_of_ad (p : X) (x : G) (hx : B.ad p x = x) : B.conj x p = p := by
  rw [TwistedSpace.conj, B.commute, right_eq_left_ad, hx, ← B.mul_left, inv_mul_cancel,
    B.one_left]

end Twisted

section Main

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {A : DiagramWeylMove Q}
  {M : DiagramIntegralCover D.M} {N : DiagramIntegralCover Q.point.model}
  (I : DiagramIntegralWeyl A M N)

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "πC" => D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) (CommAlgCat.of F (SeparableClosure F))
local notation "πM" => M.sc.affinePointsTarget (M.p ≫ M.d) (CommAlgCat.of F (SeparableClosure F))
local notation "πT" => affinePointsTarget D.T.toGrp D.t (CommAlgCat.of F (SeparableClosure F))
local notation "αT" => affinePointsTarget D.T.toGrp D.α.asIso.hom
  (CommAlgCat.of F (SeparableClosure F))

/-- The image of `a` in the original group, through the twisted centralizer. -/
abbrev twistImage : D.G.affinePoints 𝔸 :=
  Q.point.twist.D.affinePointsTarget Q.point.twist.i 𝔸 (N.sc.affinePointsTarget (N.p ≫ N.d) 𝔸 I.a)

theorem first_proj (c : D.C.affinePoints 𝔸) :
    πM (D.C.affinePointsTarget I.first 𝔸 c) = πC c :=
  congrArg (fun f => D.C.affinePointsTarget f 𝔸 c) I.mapFirst

theorem second_proj (y : N.sc.affinePoints 𝔸) :
    πM (N.sc.affinePointsTarget I.second 𝔸 y) =
      Q.point.twist.D.affinePointsTarget Q.point.twist.i 𝔸 (N.sc.affinePointsTarget (N.p ≫ N.d) 𝔸 y) :=
  congrArg (fun f => N.sc.affinePointsTarget f 𝔸 y) I.mapSecond

omit I in
theorem proj_unit {x : M.sc.affinePoints 𝔸} (hx : x ∈ unramifiedUnit M.model) :
    πM x ∈ unramifiedUnit D.M := by
  rw [M.unramified] at hx
  exact hx.1

theorem first_unit {c : D.C.affinePoints 𝔸} (hc : c ∈ unramifiedUnit D.L) :
    D.C.affinePointsTarget I.first 𝔸 c ∈ unramifiedUnit M.model :=
  I.integralFirst (Subgroup.mem_map_of_mem _ hc)

theorem second_unit {y : N.sc.affinePoints 𝔸} (hy : y ∈ unramifiedUnit N.model) :
    N.sc.affinePointsTarget I.second 𝔸 y ∈ unramifiedUnit M.model :=
  I.integralSecond (Subgroup.mem_map_of_mem _ hy)

theorem difference_unit : I.difference ∈ unramifiedUnit M.model := by
  unfold DiagramIntegralWeyl.difference DiagramIntegralWeyl.lift
  rw [MulAut.conj_apply]
  exact mul_mem (inv_mem (first_unit I I.unitN)) (mul_mem (mul_mem (first_unit I Q.pair.unitC)
    (second_unit I I.unitA)) (inv_mem (first_unit I Q.pair.unitC)))

theorem last_unit : I.last ∈ unramifiedUnit M.model := by
  unfold DiagramIntegralWeyl.last
  rw [MulAut.conj_apply]
  exact mul_mem (mul_mem (inv_mem (first_unit I Q.pair.unitC)) (difference_unit I))
    (inv_mem (inv_mem (first_unit I Q.pair.unitC)))

theorem last_eq :
    πM I.last = (πC Q.pair.g₀)⁻¹ * (πC I.n)⁻¹ * πC Q.pair.g₀ * twistImage I := by
  rw [DiagramIntegralWeyl.last, DiagramIntegralWeyl.difference, MulAut.conj_apply,
    MulAut.conj_apply]
  simp only [DiagramIntegralWeyl.lift, map_mul, map_inv, inv_inv, first_proj, second_proj]
  group

theorem difference_eq :
    πM I.difference = πC Q.pair.g₀ * πM I.last * (πC Q.pair.g₀)⁻¹ := by
  rw [DiagramIntegralWeyl.last, MulAut.conj_apply]
  simp only [DiagramIntegralWeyl.lift, map_mul, map_inv, inv_inv, first_proj]
  group

theorem total_eq : I.total = πC Q.pair.g₀ * twistImage I := by
  rw [DiagramIntegralWeyl.total, last_eq, map_mul]
  group

theorem total_eq' : I.total = πC I.n * πM I.difference * πC Q.pair.g₀ := by
  rw [DiagramIntegralWeyl.total, difference_eq, map_mul]
  group

theorem actsA_image : GeometricLie.ConjugatesTori Ω (Q.torus.w ≫ Q.pair.s)
    (Q.torus.w ≫ Q.pair.s) (twistImage I) A.action := by
  have h := conjugatesTori_map I.actsA Q.point.twist.i
  rwa [Q.torus.square] at h

/-- The image of the last conjugator centralizes the fixed torus `W` in `G`. -/
theorem last_centralizes :
    (GroupScheme.baseChange (algebraBaseMap F Ω)).map (Q.torus.w ≫ Q.pair.s) ≫
      (((GroupScheme.baseChange (algebraBaseMap F Ω)).obj D.G).innerIso
        (GeometricLie.sectionOver Ω (πM I.last))).hom =
    (GroupScheme.baseChange (algebraBaseMap F Ω)).map (Q.torus.w ≫ Q.pair.s) := by
  rw [last_eq]
  exact centralizes_of_chain (actsA_image I) Q.pair.conjG I.actsN A.restrict

omit I in
theorem ad_origin (g : D.G.affinePoints 𝔸) :
    B.ad O.δ g = D.G.affinePointsTarget D.θ.asIso.hom 𝔸 g :=
  DFunLike.congr_fun O.action g

omit I in
theorem theta_torus (x : affinePoints D.T.toGrp 𝔸) :
    D.G.affinePointsTarget D.θ.asIso.hom 𝔸 (πT x) = πT (αT x) :=
  congrArg (fun f => affinePointsTarget D.T.toGrp f 𝔸 x) D.restrict

theorem ad_base_twistImage : B.ad Q.point.twist.base (twistImage I) = twistImage I := by
  have e : Q.point.twist.i ≫ Q.point.twist.α.asIso.hom = Q.point.twist.i :=
    FixedLeviCentralizerProof.comp_hom_eq_of_isConnectedFixed Q.point.twist.neutral
  exact (DFunLike.congr_fun Q.point.twist.action (twistImage I)).trans
    (congrArg (fun f => Q.point.twist.D.affinePointsTarget f 𝔸
      (N.sc.affinePointsTarget (N.p ≫ N.d) 𝔸 I.a)) e)

/-- The new product `g a` takes `η` to `ν θ`, as `g` does, since `a` fixes `η`. -/
theorem transform_eq :
    B.conj I.total⁻¹ Q.point.twist.base = B.left (πT Q.coordinate.ν) O.δ := by
  rw [total_eq, mul_inv_rev, B.conj_mul,
    conj_eq_of_ad B Q.point.twist.base (twistImage I)⁻¹ ?_, Q.point.transform]
  rw [map_inv, ad_base_twistImage]

/-- Conjugating `x θ` by `n t` gives `w(t x θ(t)⁻¹) θ`, when `t` is the image of `tp`. -/
theorem conj_step {tp : affinePoints D.T.toGrp 𝔸} (htp : πT tp = πM I.difference)
    (x : affinePoints D.T.toGrp 𝔸) :
    B.conj ((πM I.difference)⁻¹ * (πC I.n)⁻¹) (B.left (πT x) O.δ) =
      B.left (πT (diagramExtensionPoints (CommGroupScheme.groupHom A.w.hom)
        (tp * x * (αT tp)⁻¹))) O.δ := by
  rw [conj_left_ad, DiagramTorsionCoordinate.conjugatesTori_apply I.actsN, ← htp]
  simp only [ad_origin, map_mul, map_inv, DiagramWeylQuotient.theta_fixes D, theta_torus]
  congr 1
  group

/-- Comparing the two expressions of the transform of `η` gives `w(t ν θ(t)⁻¹) = ν`. -/
theorem coordinate_fixed {tp : affinePoints D.T.toGrp 𝔸} (htp : πT tp = πM I.difference) :
    diagramExtensionPoints (CommGroupScheme.groupHom A.w.hom)
      (tp * Q.coordinate.ν * (αT tp)⁻¹) = Q.coordinate.ν := by
  have h1 := transform_eq I
  rw [total_eq', mul_inv_rev, mul_inv_rev, B.conj_mul, Q.point.transform, conj_step I htp] at h1
  exact UnramifiedTwistAlignment.injective D.t D.maxT.2.1 ((B.left_bijective O.δ).injective h1)

omit I in
/-- The changed projection and identification differ from `ξ` and `d` by `w` and `w'`. -/
theorem projection_iff (y : affinePoints D.T.toGrp 𝔸) (z : affinePoints Q.pair.B.toGrp 𝔸) :
    diagramExtensionPoints A.projection y =
        diagramExtensionPoints (CommGroupScheme.groupHom A.target.hom) z ↔
      diagramExtensionPoints D.ξ (diagramExtensionPoints (CommGroupScheme.groupHom A.w.inv) y) =
        diagramExtensionPoints (CommGroupScheme.groupHom Q.pair.d.hom) z := by
  have e1 : diagramExtensionPoints A.projection y =
      diagramExtensionPoints (CommGroupScheme.groupHom A.w'.inv) (diagramExtensionPoints D.ξ
        (diagramExtensionPoints (CommGroupScheme.groupHom A.w.inv) y)) := by
    rw [DiagramWeylMove.projection, DiagramTorsionCoordinate.ext_comp,
      DiagramTorsionCoordinate.ext_comp]
  have e2 : diagramExtensionPoints (CommGroupScheme.groupHom A.target.hom) z =
      diagramExtensionPoints (CommGroupScheme.groupHom A.w'.inv)
        (diagramExtensionPoints (CommGroupScheme.groupHom Q.pair.d.hom) z) :=
    DiagramTorsionCoordinate.ext_comp (CommGroupScheme.groupHom Q.pair.d.hom)
      (CommGroupScheme.groupHom A.w'.inv) z
  rw [e1, e2]
  exact (ext_injective A.w'.symm).eq_iff

/-- The integral and geometric identities of the modified diagram. -/
theorem change : I.Change := by
  obtain ⟨sp, hsp⟩ := exists_of_centralizes Q.torus.w Q.pair.s Q.torus.centralizer (πM I.last)
    (last_centralizes I)
  set tp := diagramExtensionPoints (CommGroupScheme.groupHom Q.pair.c.hom) sp with htp_def
  have htp : πT tp = πM I.difference := by
    rw [htp_def, DiagramTorsionCoordinate.conjugatesTori_apply Q.pair.conjG sp, hsp,
      difference_eq]
  have hfix := coordinate_fixed I htp
  have hcomm : ∀ a b : affinePoints D.T.toGrp 𝔸, a * b = b * a := fun a b => by
    let : CommGroup (affinePoints D.T.toGrp 𝔸) := Hom.commGroup
    exact mul_comm a b
  have hν : diagramExtensionPoints (CommGroupScheme.groupHom A.w.inv) Q.coordinate.ν =
      tp * (αT tp)⁻¹ * Q.coordinate.ν := by
    conv_lhs => rw [← hfix]
    rw [ext_inv_hom, mul_assoc, mul_assoc, hcomm Q.coordinate.ν]
  have hwinv : ∀ x, diagramExtensionPoints (CommGroupScheme.groupHom A.w.inv) (A.coordinate x) =
      tp * (αT tp)⁻¹ * x := by
    intro x
    rw [DiagramWeylMove.coordinate,
      map_mul (diagramExtensionPoints (CommGroupScheme.groupHom A.w.inv)), hν, ext_inv_hom]
    group
  have hcoord : ∀ x, diagramExtensionPoints (CommGroupScheme.groupHom A.w.hom)
      (tp * x * (αT tp)⁻¹) = A.coordinate x := by
    intro x
    have e : tp * x * (αT tp)⁻¹ =
        (tp * Q.coordinate.ν * (αT tp)⁻¹) * (Q.coordinate.ν⁻¹ * x) := by
      rw [mul_assoc tp Q.coordinate.ν, hcomm Q.coordinate.ν, mul_assoc tp x, hcomm x]
      group
    rw [e, map_mul, hfix, DiagramWeylMove.coordinate]
  have hξ : diagramExtensionPoints D.ξ (tp * (αT tp)⁻¹) = 1 := (D.quotient.2 _).mpr ⟨tp, rfl⟩
  have hconj : ∀ y, B.conj I.total⁻¹ y =
      B.conj ((πM I.difference)⁻¹ * (πC I.n)⁻¹) (B.conj (πC Q.pair.g₀)⁻¹ y) := by
    intro y
    rw [total_eq', mul_inv_rev, mul_inv_rev, B.conj_mul]
  have sp_unit : sp ∈ unramifiedUnit Q.pair.MS := by
    rw [Q.pair.modelS.2.2.2, Subgroup.mem_comap, hsp]
    exact proj_unit (last_unit I)
  have tp_unit : tp ∈ unramifiedUnit D.Q := by
    rw [D.modelT.2.2.2, Subgroup.mem_comap, htp]
    exact proj_unit (difference_unit I)
  refine
    { unitH := mul_mem (inv_mem I.unitM) Q.pair.unitH
      unitC := mul_mem I.unitN Q.pair.unitC
      unitG := ?_
      unitT := difference_unit I
      unitLast := last_unit I
      conjH := ?_
      conjG := ?_
      toral := ⟨sp, sp_unit, tp, tp_unit, hsp.symm, htp.symm, rfl, hν⟩
      finalMap := ?_
      transform := transform_eq I
      image := ?_
      family := fun x y => ⟨⟨fun h => ?_, fun h => ?_⟩, fun z => ?_⟩ }
  · rw [map_mul]
    refine mul_mem ?_ Q.pair.unitG
    rw [← first_proj I]
    exact proj_unit (first_unit I I.unitN)
  · rw [map_mul, map_inv]
    exact conjugatesTori_trans Q.pair.conjH (conjugatesTori_symm I.actsM)
  · rw [map_mul]
    exact conjugatesTori_trans Q.pair.conjG I.actsN
  · rw [← hsp]
    exact conjugatesTori_self Q.pair.s sp
  · rw [projection_iff, hν, map_mul, hξ, one_mul]
    exact Q.coordinate.image
  · rw [hconj, h, conj_step I htp, hcoord]
  · apply conj_injective B ((πM I.difference)⁻¹ * (πC I.n)⁻¹)
    rw [← hconj, h, conj_step I htp, hcoord]
  · rw [projection_iff, hwinv, map_mul, hξ, one_mul]

end Main

end DiagramWeylChange

end Langlands.Endoscopy.Weighted
