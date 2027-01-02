import Langlands.Stabilization.Descent.PGL2Centralizer
import Langlands.Stabilization.Descent.PGL2InvolutionProof
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.Endoscopy.EllipticSL2.SchemeProof
import Langlands.GroupScheme.SpecialLinearTorus
import Langlands.GroupScheme.AffineHomImageProof
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.GroupScheme.Torus.DiagonalizablePower
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Absolute.BorelContaining
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # Scheme centralizers of the projective involution over the rationals -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory (toUnit toUnit_unique)
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic Endoscopy.SimultaneousTransfer

namespace PGL2Involution

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

local notation "A" => CommRingCat.of ℚ
private abbrev U (k : Type) [Field k] [Algebra ℚ k] := (algSpec A).obj (Opposite.op (CommAlgCat.of ℚ k))
local notation "Ω" => AlgebraicClosure ℚ
local notation "N" => normTorus.toGrp

open Endoscopy.EllipticSL2 Matrix
open Matrix.ProjGenLinGroup (mk mk_surjective)

private theorem norm_geometry : IsTorus N ∧ IsAnisotropic N := by
  let : Fact (¬ IsSquare (-1 : ℚ)) := ⟨fun h => by have := h.nonneg; norm_num at this⟩
  have h := Endoscopy.EllipticSL2.scheme ℚ (-1)
  exact ⟨h.2.2.1.1, h.2.1⟩

variable {G : OverQ} (q : GLscheme ⟶ G)

private def liftPoint (g : GL2 ℚ) : rationalPoints G :=
  rationalPoints.map q ((GaloisPointComparison.rationalCoeffEquiv ℚ GLscheme).symm
    ((GeneralLinear.affinePointsEquiv (Fin 2) A (CommAlgCat.of ℚ ℚ)).symm g))

variable {k : Type} [Field k] [Algebra ℚ k]
  (e : G.affinePoints (CommAlgCat.of ℚ k) ≃* PGL2 k)
  (he : ∀ x, e (GLscheme.affinePointsTarget q (CommAlgCat.of ℚ k) x) =
    mk (GeneralLinear.affinePointsEquiv (Fin 2) A (CommAlgCat.of ℚ k) x))

private theorem extend_coeff (a : CommAlgCat.of ℚ ℚ ⟶ CommAlgCat.of ℚ k)
    (x : G.affinePoints (CommAlgCat.of ℚ ℚ)) :
    toUnit (U k) ≫ (GaloisPointComparison.rationalCoeffEquiv ℚ G).symm x =
      (algSpec A).map a.op ≫ x := by
  let y := (GaloisPointComparison.rationalCoeffEquiv ℚ G).symm x
  have h : (algSpec A).map a.op ≫ GaloisPointComparison.rationalCoeffEquiv ℚ G y =
      toUnit (U k) ≫ y := by
    change (algSpec A).map a.op ≫
      (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso ℚ).hom ≫ y = _
    rw [← Category.assoc]
    exact congrArg (· ≫ y) (toUnit_unique _ _)
  dsimp only [y] at h
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

include he in
private theorem eval_lift (g : GL2 ℚ) :
    e (toUnit (U k) ≫ liftPoint q g) = mk (GeneralLinearGroup.map (algebraMap ℚ k) g) := by
  let a : CommAlgCat.of ℚ ℚ ⟶ CommAlgCat.of ℚ k := CommAlgCat.ofHom (Algebra.ofId ℚ k)
  rw [liftPoint, rationalPoints.map_apply, ← Category.assoc, extend_coeff a,
    ← affinePointsTarget_apply, he, GeneralLinear.affinePointsEquiv_naturality,
    MulEquiv.apply_symm_apply]
  rfl

/-- Inversion on norm-one units switches the `(i,1)` matrix convention of
`schemeEmbed` to the `(1,i)` convention with multiplication by `i` given by `M`. -/
private def normMatrix : N ⟶ GLscheme :=
  CommGroupScheme.groupHom ((-1 : ℤ) • 𝟙 normTorus) ≫
  schemeEmbed (-1 : ℚ) ≫ SpecialLinear.inclusion (Fin 2) A

include he in
private theorem eval_norm (x : U k ⟶ (N).X) :
    e (x ≫ (normMatrix ≫ q).hom.hom) =
      mk (SpecialLinearGroup.toGL (embed (algebraMap ℚ k (-1))
        (affineTorusEquiv (-1 : ℚ) (CommAlgCat.of ℚ k) x⁻¹))) := by
  rw [Grp.comp_hom_hom, ← Category.assoc, ← affinePointsTarget_apply, he,
    normMatrix, Grp.comp_hom_hom, ← Category.assoc, comp_groupHom_zsmul, _root_.zpow_neg_one,
    show (CommGroupScheme.groupHom (𝟙 normTorus)).hom.hom = 𝟙 _ from rfl, Category.comp_id,
    Grp.comp_hom_hom, ← Category.assoc,
    SpecialLinear.affinePointsEquiv_inclusion, affinePointsEquiv_schemeEmbed]

private theorem square_surjective (x : U Ω ⟶ (N).X) : ∃ y : U Ω ⟶ (N).X, y ^ 2 = x := by
  let B := Lie.affineBaseChangeEquiv ℚ Ω N Ω
  have hs := (norm_geometry.1.baseChange (K := Ω)).isRelativeTorus.isSplitTorus_of_isAlgClosed
  obtain ⟨I, _, ⟨s⟩⟩ := hs
  let d : (U Ω ⟶ (N).X) ≃* (I → Ωˣ) := B.symm.trans
    ((isoPointsEquiv s _).trans (splitTorus.algebraPointsEquiv I Ω))
  have hr (i : I) : ∃ u : Ωˣ, u ^ 2 = d x i := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (d x i : Ω) zero_lt_two
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact (d x i).ne_zero (by simpa using hr.symm)
    exact ⟨Units.mk0 r hr0, Units.ext hr⟩
  choose a ha using hr
  refine ⟨d.symm a, d.injective ?_⟩
  rw [map_pow, MulEquiv.apply_symm_apply]
  exact funext ha

private theorem range_le_geom {H B : OverQ} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {i : H ⟶ G} {j : B ⟶ G} (hj : IsClosedSubgroup j)
    (h : ∀ x : U Ω ⟶ H.X, x ≫ i.hom.hom ∈ (SubgroupFunctor.range j).carrier (U Ω)) :
    SubgroupFunctor.range i ≤ SubgroupFunctor.range j := by
  have : Smooth H.X.hom := affineCartierSmooth ℚ _ inferInstance inferInstance
  have := Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℚ _ H.X.hom
  exact SplitExistence.range_le_of_extPoints Ω hj (fun x => SubgroupFunctor.mem_range.mp (h x))

private theorem kernel_le_geom {T B : OverQ} [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom B.X.hom] (f : T ⟶ G) (g : T ⟶ B)
    (h : ∀ x : U Ω ⟶ T.X, x ≫ f.hom.hom = 1 → x ≫ g.hom.hom = 1) :
    SubgroupFunctor.range (kernelι f) ≤ SubgroupFunctor.range (kernelι g) := by
  have : IsSeparated G.X.hom := IsSeparated.of_isAffineHom _
  have : IsSeparated B.X.hom := IsSeparated.of_isAffineHom _
  have hf : IsClosedSubgroup (kernelι f) := inferInstanceAs (IsClosedImmersion (kernelι f).hom.hom.left)
  have := hf.isAffineHom
  have : LocallyOfFiniteType (kernel f).X.hom := by
    rw [← Over.w (kernelι f).hom.hom]
    infer_instance
  apply range_le_geom (inferInstanceAs (IsClosedImmersion (kernelι g).hom.hom.left))
  intro x
  exact (mem_range_kernelι_iff g _).mpr (h _ (kernelPointsEquiv f _ x).property)

/-- Compare two fppf image factorizations with the same full kernel. The
geometric surjectivity of squaring identifies its image with the source torus. -/
private theorem descend_square {T : CommGroupScheme (Spec A)}
    (hT : IsTorus T.toGrp) (f : T.toGrp ⟶ G) (hG : IsConnectedReductive G)
    (hs : ∀ x : U Ω ⟶ T.X, ∃ y : U Ω ⟶ T.X, y ^ 2 = x)
    (hk : ∀ x : U Ω ⟶ T.X, x ≫ f.hom.hom = 1 ↔ x ^ 2 = 1) :
    ∃ j : T.toGrp ⟶ G, IsClosedSubgroup j ∧
      ∀ x : U Ω ⟶ T.X, (x ^ 2) ≫ j.hom.hom = x ≫ f.hom.hom := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hT.smooth
  let s := powerHom T.toGrp 2
  have hker : SubgroupFunctor.range (kernelι s) = SubgroupFunctor.range (kernelι f) := by
    apply le_antisymm
    · apply kernel_le_geom
      intro x hx
      exact (hk x).mpr ((powerHom_points _ 2 x).symm.trans hx)
    · apply kernel_le_geom
      intro x hx
      exact (powerHom_points _ 2 x).trans ((hk x).mp hx)
  obtain ⟨I, p, i, _, hI, hi, hpi, hp⟩ := affineHomImage ℚ _ _ f
  obtain ⟨J, r, l, _, hJ, hl, hrl, hr⟩ := affineHomImage ℚ _ _ s
  have hlr : SubgroupFunctor.range (𝟙 T.toGrp) ≤ SubgroupFunctor.range l := by
    apply range_le_geom hl
    intro x
    obtain ⟨y, rfl⟩ := hs x
    apply SubgroupFunctor.mem_range.mpr
    refine ⟨y ≫ r.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, hrl, Grp.id_hom_hom, Category.comp_id]
    exact powerHom_points T.toGrp 2 y
  have hrep : (SubgroupFunctor.range l).IsRepresentedBy (𝟙 T.toGrp) :=
    ⟨inferInstance, le_antisymm hlr (by rw [SubgroupFunctor.range_id]; exact fun _ _ _ => Subgroup.mem_top _)⟩
  have hl' : (SubgroupFunctor.range l).IsRepresentedBy l := ⟨hl.mono_overHom, rfl⟩
  let a := hl'.isoOfIsRepresentedBy hrep
  have ha : a.hom = l := (Category.comp_id a.hom).symm.trans
    (hl'.isoOfIsRepresentedBy_hom_comp hrep)
  rw [hker] at hr
  have : IsAffine I.X.left := isAffine_of_isAffineHom I.X.hom
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  let b := FppfQuotientComparison.iso hr hp
  let c := a.symm ≪≫ b
  refine ⟨c.hom ≫ i, hi.iso_comp c, ?_⟩
  have hc : s ≫ c.hom ≫ i = f := by
    rw [← hrl, ← ha, Category.assoc, show c.hom = a.inv ≫ b.hom from rfl,
      Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, FppfQuotientComparison.iso_fac, hpi]
  intro x
  rw [← hc, Grp.comp_hom_hom s, ← Category.assoc]
  exact congrArg (· ≫ (c.hom ≫ i).hom.hom) (powerHom_points _ 2 x).symm

omit [Algebra ℚ k] in
private theorem scalar_square [CharZero k] (d : k) (hd : d = -1) (z : Torus d) :
    mk (SpecialLinearGroup.toGL (embed d z)) = 1 ↔ z ^ 2 = 1 := by
  subst d
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨c, hc⟩
    have hc2 := congrArg GeneralLinearGroup.det hc
    rw [GeneralLinearGroup.det_scalar, SpecialLinearGroup.coeToGL_det, Fintype.card_fin] at hc2
    apply embed_injective (-1 : k)
    apply SpecialLinearGroup.toGL_injective
    rw [map_pow, map_pow, ← hc, ← map_pow, hc2, map_one, map_one, map_one]
  · intro h
    let w := z.val.val
    have h1 : w * w = 1 := by
      rw [sq] at h
      exact congrArg (fun z => z.val.val) h
    have hnorm : w.norm = 1 := (norm_eq w).symm.trans
      (congrArg Units.val (MonoidHom.mem_ker.mp z.property))
    have hi : w.im = 0 := by
      have hre := congrArg QuadraticAlgebra.re h1
      simp [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_one] at hre hnorm
      apply sq_eq_zero_iff.mp
      linear_combination (hnorm - hre) / 2
    have hr : w.re ^ 2 = 1 := by simpa [QuadraticAlgebra.norm_def, hi, sq] using hnorm
    refine ⟨Units.mk0 w.re (by intro h0; simp [h0] at hr), ?_⟩
    apply Units.ext
    change (GeneralLinearGroup.scalar (Fin 2) _).val = matrix (-1) w
    simp [GeneralLinearGroup.coe_scalar, matrix_apply, hi, Matrix.diagonal_fin_two]

include he in
private theorem norm_kernel (x : U k ⟶ (N).X) :
    x ≫ (normMatrix ≫ q).hom.hom = 1 ↔ x ^ 2 = 1 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  rw [← e.map_eq_one_iff, eval_norm q e he, scalar_square _ (by simp),
    ← map_pow, MulEquiv.map_eq_one_iff, inv_pow, inv_eq_one]

omit [Algebra ℚ k] in
private theorem scalar_normalize [IsAlgClosed k] (g : GL2 k) :
    ∃ y : GL2 k, mk y = mk g ∧ GeneralLinearGroup.det y = 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (((GeneralLinearGroup.det g)⁻¹ : kˣ) : k)
    zero_lt_two
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact ((GeneralLinearGroup.det g)⁻¹).ne_zero (by simpa using hr.symm)
  let c := Units.mk0 r hr0
  have hc : c ^ 2 = (GeneralLinearGroup.det g)⁻¹ := Units.ext hr
  refine ⟨g * GeneralLinearGroup.scalar (Fin 2) c, by rw [map_mul, ProjGenLinGroup.mk_scalar, mul_one], ?_⟩
  rw [map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin, hc, mul_inv_cancel]

omit [Algebra ℚ k] in
private theorem matrix_range [IsAlgClosed k] [CharZero k] (h : PGL2InvolutionStatement)
    (d : k) (hd : d = -1) (g : PGL2 k) :
    (∃ z : Torus d, mk (SpecialLinearGroup.toGL (embed d z)) = g) ↔ g ∈ torus k := by
  subst d
  constructor
  · rintro ⟨z, rfl⟩
    rw [mk_mem_torus, (h k).2.2.1]
    refine ⟨z.val.val.re, -z.val.val.im, ?_⟩
    change matrix (-1) z.val.val = _
    simp [matrix_apply]
  · intro hg
    obtain ⟨x, rfl⟩ := mk_surjective g
    obtain ⟨y, hy, hy1⟩ := scalar_normalize x
    rw [← hy, mk_mem_torus, (h k).2.2.1] at hg
    obtain ⟨a, b, hab⟩ := hg
    let w : Extension (-1 : k) := ⟨a, -b⟩
    have hw : matrix (-1) w = y.val := by simp [matrix_apply, w, hab]
    have hn : Algebra.norm k w = 1 := by
      rw [← det_matrix, hw]
      exact congrArg Units.val hy1
    have hu : w * star w = 1 := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← norm_eq, hn, map_one]
    let u : (Extension (-1 : k))ˣ := ⟨w, star w, hu, (mul_comm _ _).trans hu⟩
    have hz : u ∈ Torus (-1 : k) := MonoidHom.mem_ker.mpr (Units.ext hn)
    exact ⟨⟨u, hz⟩, (congrArg mk (Units.ext hw)).trans hy⟩

private def regularPoint : rationalPoints G := liftPoint q (nearby ℚ 1 (by norm_num))

include he in
private theorem eval_point : e (toUnit (U k) ≫ point q) = epsilon k := by
  unfold epsilon
  refine (eval_lift q e he (M ℚ)).trans (congrArg mk ?_)
  apply GeneralLinearGroup.ext
  intro i j
  change algebraMap ℚ k (!![0, -1; 1, 0] i j) = !![0, -1; 1, 0] i j
  fin_cases i <;> fin_cases j <;> simp

include he in
private theorem mem_regular (h : PGL2InvolutionStatement) (x : U k ⟶ G.X) :
    x ∈ (pointCentralizer G (regularPoint q)).carrier (U k) ↔ e x ∈ torus k := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  have hn : (1 : k) ^ 2 + 1 ≠ 0 := by norm_num
  have hr : e (toUnit (U k) ≫ regularPoint q) = mk (nearby k 1 hn) := by
    refine (eval_lift q e he (nearby ℚ 1 (by norm_num))).trans (congrArg mk ?_)
    apply GeneralLinearGroup.ext
    intro i j
    change algebraMap ℚ k (!![1, -1; 1, 1] i j) = !![1, -1; 1, 1] i j
    fin_cases i <;> fin_cases j <;> simp
  have hc := ((h k).2.2.2.2.2.2.2 1 hn).2.1 one_ne_zero
  rw [mem_pointCentralizer, ← e.injective.eq_iff, map_mul, map_mul, hr,
    ← hc, Subgroup.mem_centralizer_singleton_iff, eq_comm]

private theorem geom_eq {B H : OverQ} {i : B ⟶ G} {j : H ⟶ G}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    (h : ∀ x : U Ω ⟶ G.X, x ∈ (SubgroupFunctor.range i).carrier (U Ω) ↔
      x ∈ (SubgroupFunctor.range j).carrier (U Ω)) :
    SubgroupFunctor.range i = SubgroupFunctor.range j := by
  have := hi.isAffineHom
  have := hj.isAffineHom
  have : IsClosedImmersion i.hom.hom.left := hi
  have : IsClosedImmersion j.hom.hom.left := hj
  have : LocallyOfFiniteType B.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have : LocallyOfFiniteType H.X.hom := by rw [← Over.w j.hom.hom]; infer_instance
  exact le_antisymm
    (range_le_geom hj fun x => (h _).mp (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩))
    (range_le_geom hi fun x => (h _).mpr (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩))

/-- The projective image is the full scheme centralizer of the class of `1 + M`. -/
private theorem torus_model (hG : IsConnectedReductive G) (h : PGL2InvolutionStatement)
    (coord : Coordinates q Ω) : ∃ j : N ⟶ G, IsClosedSubgroup j ∧
      SubgroupFunctor.range j = pointCentralizer G (regularPoint q) := by
  obtain ⟨e, he⟩ := coord
  obtain ⟨j, hj, hjx⟩ := descend_square (T := normTorus) norm_geometry.1 (normMatrix ≫ q)
    hG square_surjective (norm_kernel q e he)
  have := hG.isAffineHom
  have := hG.smooth
  have : IsSeparated G.X.hom := IsSeparated.of_isAffineHom _
  obtain ⟨B, i, hi, hic⟩ := pointCentralizer_isClosedRepresentable G (regularPoint q)
  refine ⟨j, hj, ?_⟩
  rw [← hi.2]
  apply geom_eq hj hic
  intro x
  rw [hi.2, mem_regular q e he h, ← matrix_range h (algebraMap ℚ Ω (-1)) (by simp)]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    obtain ⟨z, rfl⟩ := square_surjective y
    rw [hjx, eval_norm q e he]
    exact ⟨_, rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := (affineTorusEquiv (-1 : ℚ) (CommAlgCat.of ℚ Ω)).surjective z
    refine SubgroupFunctor.mem_range.mpr ⟨y⁻¹ ^ 2, e.injective ?_⟩
    rw [hjx, eval_norm q e he, inv_inv, hz]

/-- An irreducible reduced test covered on geometric points by two inverse images
of a closed subgroup factors through one of them. -/
private theorem two_closed {H : OverQ} {j : H ⟶ G} (hj : IsClosedSubgroup j)
    {X : Over (Spec A)} [LocallyOfFiniteType X.hom] [IsReduced X.left]
    [IrreducibleSpace X.left] (f g : X ⟶ G.X)
    (h : ∀ x : U Ω ⟶ X, x ≫ f ∈ (SubgroupFunctor.range j).carrier (U Ω) ∨
      x ≫ g ∈ (SubgroupFunctor.range j).carrier (U Ω)) :
    f ∈ (SubgroupFunctor.range j).carrier X ∨ g ∈ (SubgroupFunctor.range j).carrier X := by
  have : IsClosedImmersion j.hom.hom.left := hj
  let Z := Set.range j.hom.hom.left
  have hc : IsClosed Z := j.hom.hom.left.isClosedEmbedding.isClosed_range
  have hx (p : X ⟶ G.X) (x : U Ω ⟶ X)
      (hm : x ≫ p ∈ (SubgroupFunctor.range j).carrier (U Ω)) :
      x.left (IsLocalRing.closedPoint Ω) ∈ p.left ⁻¹' Z := by
    obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hm
    refine ⟨z.left (IsLocalRing.closedPoint Ω), ?_⟩
    exact congrArg (fun a => a.left (IsLocalRing.closedPoint Ω)) hz
  have hall : Set.univ ⊆ (f.left ⁻¹' Z) ∪ (g.left ⁻¹' Z) := by
    have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
    rw [← closure_closedPoints (X := X.left)]
    apply closure_minimal _ ((hc.preimage f.left.continuous).union (hc.preimage g.left.continuous))
    intro t ht
    obtain ⟨x, rfl⟩ := SplitExistence.exists_extPoint_apply Ω t ht
    exact (h x).imp (hx f x) (hx g x)
  have factor (p : X ⟶ G.X) (hp : Set.univ ⊆ p.left ⁻¹' Z) :
      p ∈ (SubgroupFunctor.range j).carrier X := by
    obtain ⟨l, hl⟩ := FiniteIndexTransfer.exists_lift_of_range_subset j.hom.hom.left p.left
      (by rintro _ ⟨x, rfl⟩; exact hp (Set.mem_univ x))
    have hl' : l ≫ H.X.hom = X.hom := by
      rw [← Over.w j.hom.hom, ← Category.assoc, hl, Over.w p]
    exact SubgroupFunctor.mem_range.mpr ⟨Over.homMk l hl', Over.OverMorphism.ext hl⟩
  exact (isPreirreducible_iff_isClosed_union_isClosed.mp PreirreducibleSpace.isPreirreducible_univ _ _
    (hc.preimage f.left.continuous) (hc.preimage g.left.continuous) hall).imp (factor f) (factor g)

private theorem point_in_model (h : PGL2InvolutionStatement) (coord : Coordinates q ℚ)
    {j : N ⟶ G} (hr : SubgroupFunctor.range j = pointCentralizer G (regularPoint q)) :
    point q ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec A))) := by
  obtain ⟨e, he⟩ := coord
  have hm : toUnit (U ℚ) ≫ point q ∈ (SubgroupFunctor.range j).carrier (U ℚ) := by
    rw [hr, mem_regular q e he h, eval_point q e he, epsilon, mk_mem_torus, upstairs,
      Subgroup.mem_centralizer_singleton_iff]
  let b := (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso ℚ).inv
  have hx := (SubgroupFunctor.range j).comp_mem b hm
  have hb : b ≫ toUnit (U ℚ) = 𝟙 _ := toUnit_unique _ _
  rwa [← Category.assoc, hb, Category.id_comp] at hx

private theorem model_self {j : N ⟶ G}
    (hr : SubgroupFunctor.range j = pointCentralizer G (regularPoint q)) :
    torusCentralizer (T := normTorus) j = SubgroupFunctor.range j := by
  refine le_antisymm ?_ (range_le_torusCentralizer _)
  intro X g hg
  rw [hr, mem_pointCentralizer]
  have ha : toUnit X ≫ regularPoint q ∈ (SubgroupFunctor.range j).carrier X := by
    rw [hr, mem_pointCentralizer]
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp ha
  have h := hg X (𝟙 X) y
  rw [Category.id_comp, hy] at h
  exact h.eq

variable (hG : IsConnectedReductive G)

private theorem neutral_closed : IsClosedSubgroup (neutralι q hG) :=
  (IdentityComponent.isClosedSubgroup_identityComponentι _).comp (central q hG).closed

private theorem model_le_neutral {j : N ⟶ G}
    (hp : point q ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec A)))) :
    SubgroupFunctor.range j ≤ SubgroupFunctor.range (neutralι q hG) := by
  have hn := norm_geometry.1.connectedSpace
  have ht : SubgroupFunctor.range j ≤ endomorphismFixedSubgroup (adjointAt (Iso.refl G) (point q)).hom := by
    intro X x hx
    obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hp
    have hc := range_le_torusCentralizer (T := normTorus) j X hx X (𝟙 X) (toUnit X ≫ z)
    rw [Category.id_comp, Category.assoc, hz] at hc
    rw [mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom, Iso.refl_hom,
      Category.id_comp, comp_innerIso_hom, mul_inv_eq_iff_eq_mul]
    exact hc.eq.symm
  let m := (central q hG).represents.factorHom j ht
  have hm : m ≫ (central q hG).hom = j := (central q hG).represents.factorHom_comp j ht
  have hf : IdentityComponent.factor (central q hG).group m ≫ neutralι q hG = j := by
    rw [neutralι, ← Category.assoc, IdentityComponent.factor_identityComponentι, hm]
  rw [← hf]
  exact SubgroupFunctor.range_comp_le _ _

private theorem mem_full (X : Over (Spec A)) (x : X ⟶ (identityComponent (central q hG).group).X) :
    (toUnit X ≫ point q) * (x ≫ (neutralι q hG).hom.hom) =
      (x ≫ (neutralι q hG).hom.hom) * (toUnit X ≫ point q) := by
  have hx : x ≫ (neutralι q hG).hom.hom ∈ (SubgroupFunctor.range (central q hG).hom).carrier X :=
    SubgroupFunctor.range_comp_le (identityComponentι _) (central q hG).hom X
      (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
  rw [(central q hG).represents.2, mem_endomorphismFixedSubgroup] at hx
  have ha : (adjointAt (Iso.refl G) (point q)).hom = (G.innerIso (point q)).hom :=
    Category.id_comp _
  have hinner : (x ≫ (neutralι q hG).hom.hom) ≫ (G.innerIso (point q)).hom.hom.hom =
      x ≫ (neutralι q hG).hom.hom := by
    rw [← ha]
    exact hx
  rw [comp_innerIso_hom, mul_inv_eq_iff_eq_mul] at hinner
  exact hinner

/-- The neutral component lies in one of the two closed cosets. Its identity
point excludes the coset of the reflection. -/
private theorem neutral_le_model (h : PGL2InvolutionStatement) (coord : Coordinates q Ω)
    {j : N ⟶ G} (hj : IsClosedSubgroup j)
    (hr : SubgroupFunctor.range j = pointCentralizer G (regularPoint q)) :
    SubgroupFunctor.range (neutralι q hG) ≤ SubgroupFunctor.range j := by
  obtain ⟨e, he⟩ := coord
  let D := identityComponent (central q hG).group
  let f := (neutralι q hG).hom.hom
  let d := liftPoint q (reflection ℚ)
  let g := f * (toUnit D.X ≫ d)
  have hd : e (toUnit (U Ω) ≫ d) = mk (reflection Ω) := by
    refine (eval_lift q e he (reflection ℚ)).trans (congrArg mk ?_)
    apply GeneralLinearGroup.ext
    intro i j
    change algebraMap ℚ Ω (!![1, 0; 0, -1] i j) = !![1, 0; 0, -1] i j
    fin_cases i <;> fin_cases j <;> simp
  have hcases := (h Ω).2.2.2.2.2.1
  have hg (x : U Ω ⟶ D.X) : e (x ≫ g) = e (x ≫ f) * mk (reflection Ω) := by
    dsimp only [g]
    rw [MonObj.comp_mul, map_mul, ← Category.assoc,
      toUnit_unique (x ≫ toUnit D.X) (toUnit (U Ω)), hd]
  have := Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℚ _ D.X.hom
  have hor : f ∈ (SubgroupFunctor.range j).carrier D.X ∨ g ∈ (SubgroupFunctor.range j).carrier D.X := by
    apply two_closed hj f g
    intro x
    rw [hr, mem_regular q e he h, mem_regular q e he h, hg, ← hcases.2.1, full,
      Subgroup.mem_centralizer_singleton_iff]
    have heq := congrArg e (mem_full q hG _ x)
    rw [map_mul, map_mul, eval_point q e he] at heq
    exact heq.symm
  rcases hor with hf | hg'
  · intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact (SubgroupFunctor.range j).comp_mem y hf
  · have hz := (SubgroupFunctor.range j).comp_mem (1 : U Ω ⟶ D.X) hg'
    rw [hr, mem_regular q e he h, hg, MonObj.one_comp, map_one, one_mul] at hz
    exact (hcases.1 hz).elim

private theorem preimage_of_regular (h : PGL2InvolutionStatement)
    (coord : ∀ (L : Type) [Field L] [Algebra ℚ L], Coordinates q L)
    (hr : SubgroupFunctor.range (neutralι q hG) = pointCentralizer G (regularPoint q)) :
    Preimage q (neutralι q hG) := by
  intro L _ _ R x
  obtain ⟨e, he⟩ := coord L
  change GLscheme.affinePointsTarget q R x ∈ (SubgroupFunctor.range (neutralι q hG)).carrier (U L) ↔ _
  rw [hr, mem_regular q e he h, he, mk_mem_torus]

private theorem stable_iso (hq : IsAdjointQuotient q) :
    ∃ e : Centralizer.stable hG (Iso.refl G) (point q) ≅ identityComponent (central q hG).group,
      e.hom ≫ neutralι q hG = Centralizer.stableι hG (Iso.refl G) (point q) := by
  have := hG.isAffineHom
  have := hG.smooth
  let i := Centralizer.stableι hG (Iso.refl G) (point q)
  obtain ⟨hi, hle, -, -, hprod, -⟩ := stableCentralizer hG (Iso.refl G) (point q)
  have hr : SubgroupFunctor.range i = SubgroupFunctor.range (neutralι q hG) := by
    apply geom_eq hi (neutral_closed q hG)
    intro x
    refine ⟨fun hx => ?_, fun hx => hle _ hx⟩
    obtain ⟨z, hz, y, hy, rfl⟩ := (hprod Ω x).mp hx
    have hc : z ∈ (center G).carrier (U Ω) := hz.1
    rw [hq.isAdjoint.center_eq_bot, SubgroupFunctor.bot_carrier, Subgroup.mem_bot] at hc
    rwa [hc, one_mul]
  have hs : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
  have hn : (SubgroupFunctor.range i).IsRepresentedBy (neutralι q hG) :=
    ⟨(neutral_closed q hG).mono_overHom, hr.symm⟩
  exact ⟨hs.isoOfIsRepresentedBy hn, hs.isoOfIsRepresentedBy_hom_comp hn⟩

private theorem semisimple_of_torus {T : CommGroupScheme (Spec A)} {j : T.toGrp ⟶ G}
    (hT : IsTorus T.toGrp) (hj : IsClosedSubgroup j)
    (hs : torusCentralizer (T := T) j = SubgroupFunctor.range j)
    (hp : point q ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec A))))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] :
    TwistedSemisimple (Iso.refl G) (point q) ∧ IsQuasiSemisimple (Iso.refl G) (point q) := by
  let b := toAlgebraicClosure ℚ
  let F := GroupScheme.baseChange b
  let S := (CommGroupScheme.baseChange b).obj T
  let t : S.toGrp ⟶ F.obj G := F.map j
  have ht : IsMaximalTorus (T := S) t :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq Ω hT hj hs
  have hsplit := ht.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  have : IsAffineHom (F.obj G).X.hom := MorphismProperty.pullback_snd _ _ inferInstance
  have : LocallyOfFiniteType (F.obj G).X.hom := MorphismProperty.pullback_snd _ _ inferInstance
  obtain ⟨B, i, f, hi, hf⟩ := exists_isBorelSubgroup_containing_splitTorus (T := S) t hsplit ht.2.1
  have hpair : IsBorelPair (T := S) i t := ⟨hi, ht, f, hf⟩
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hp
  let a := baseChangeBasePoint b T.toGrp z
  have ha : a ≫ t.hom.hom = baseChangeBasePoint b G (point q) := by
    apply (baseChangeBasePointsEquiv b G).injective
    dsimp only [t, F, a, baseChangeBasePoint]
    rw [baseChangeBasePointsEquiv_comp, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply, constantPoint_comp, hz]
  have hb : (a ≫ f.hom.hom) ≫ i.hom.hom = baseChangeBasePoint b G (point q) := by
    rw [Category.assoc, ← Grp.comp_hom_hom, hf, ha]
  let α := B.innerIso (a ≫ f.hom.hom)
  let β := GroupScheme.innerIso S.toGrp a
  have hact : F.map (adjointAt (Iso.refl G) (point q)).hom =
      ((F.obj G).innerIso (baseChangeBasePoint b G (point q))).hom := by
    rw [adjointAt, Iso.trans_hom, Iso.refl_hom, Category.id_comp]
    exact baseChange_innerIso_hom _ _
  have ei : i ≫ F.map (adjointAt (Iso.refl G) (point q)).hom = α.hom ≫ i := by
    rw [hact, ← hb]
    exact (innerIso_hom_comp _ _).symm
  have et : t ≫ F.map (adjointAt (Iso.refl G) (point q)).hom = β.hom ≫ t := by
    rw [hact, ← ha]
    exact (innerIso_hom_comp _ _).symm
  refine ⟨⟨B, S, i, t, hpair, α, β, ei, et⟩, B, S, i, t, hpair, ?_, ?_⟩
  · exact (congrArg SubgroupFunctor.range ei).trans (SubgroupFunctor.range_iso_comp α i)
  · exact (congrArg SubgroupFunctor.range et).trans (SubgroupFunctor.range_iso_comp β t)

end PGL2Involution

open PGL2Involution

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- The neutral and stable centralizers of the projective involution both
identify over the ambient group with the anisotropic norm-one torus. -/
theorem pgl2Centralizer : PGL2CentralizerStatement := by
  intro h hQ G q hG hq
  have coord := (hQ.2 G q hq).2.2
  obtain ⟨j, hj, hr⟩ := torus_model q hG h (coord (AlgebraicClosure ℚ))
  have hp := point_in_model q h (coord ℚ) hr
  have hs := model_self q hr
  have hn : SubgroupFunctor.range j = SubgroupFunctor.range (neutralι q hG) :=
    le_antisymm (model_le_neutral q hG hp) (neutral_le_model q hG h (coord _) hj hr)
  have hj' : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨hj.mono_overHom, rfl⟩
  have hn' : (SubgroupFunctor.range j).IsRepresentedBy (neutralι q hG) :=
    ⟨(neutral_closed q hG).mono_overHom, hn.symm⟩
  let e := hj'.isoOfIsRepresentedBy hn'
  have he : e.hom ≫ neutralι q hG = j := hj'.isoOfIsRepresentedBy_hom_comp hn'
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨h₁, h₂⟩ := semisimple_of_torus q (T := normTorus) norm_geometry.1 hj hs hp
  refine ⟨h₁, h₂, ?_, ⟨e, ?_⟩, preimage_of_regular q hG h coord (hn.symm.trans hr),
    stable_iso q hG hq⟩
  · rw [IsAnisotropic, ← splitRank_eq_of_iso e]
    exact norm_geometry.2
  · rw [he]
    exact isMaximalTorus_of_torusCentralizer_eq norm_geometry.1 hj hs

end Langlands.Stabilization.Descent

