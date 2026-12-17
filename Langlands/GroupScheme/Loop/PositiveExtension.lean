import Langlands.GroupScheme.Loop.SmoothPicardKernel
import Langlands.GroupScheme.AffineWeilTorusAdjunction
import Langlands.GroupScheme.Loop.ParameterMap

/-! # Extending the positive loop quotient along a coefficient field extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    {G' H' : GroupScheme (Spec (CommRingCat.of (PowerSeries L)))}
    {Q : GroupScheme (Spec (CommRingCat.of K))}
    {A B : CommAlgCat.{u} L}

local notation "κ" => CommRingCat.of K
local notation "λ₀" => CommRingCat.of L
local notation "res" => AffineWeil.restrictScalars K L
local notation "b" => baseChange (Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K L))))
local notation "c" => baseChange (Spec.algebraMap K L)

namespace DiscMapExtension

private theorem tower (K : Type u) [Field K] [Algebra K L] (A : CommAlgCat.{u} L) :
    letI : Algebra K A := Algebra.compHom A (algebraMap K L)
    IsScalarTower (PowerSeries K) (PowerSeries L) (PowerSeries A) := by
  let : Algebra K A := Algebra.compHom A (algebraMap K L)
  apply IsScalarTower.of_algebraMap_eq
  intro x
  ext n
  change PowerSeries.coeff n (PowerSeries.map (algebraMap K A) x) =
    PowerSeries.coeff n (PowerSeries.map (algebraMap L A) (PowerSeries.map (algebraMap K L) x))
  simp only [PowerSeries.coeff_map]
  rfl

/-- Positive loops on an identified pullback are the original positive
loops with the coefficient algebra viewed over the smaller field. -/
def positiveEquiv (i : (b).obj G ≅ G') (A : CommAlgCat.{u} L) :
    (positive (k := λ₀) G').obj A ≃* (positive (k := κ) G).obj ((res).obj A) := by
  letI : Algebra K A := Algebra.compHom A (algebraMap K L)
  have := tower K A
  refine MulEquiv.trans ?_ (Lie.affineBaseChangeEquiv (PowerSeries K) (PowerSeries L) G
    (PowerSeries A))
  exact
    { G'.affinePointsTarget i.inv ((disc λ₀).obj A) with
      invFun := ((b).obj G).affinePointsTarget i.hom ((disc λ₀).obj A)
      left_inv := fun x => by
        simp [Category.assoc]
        exact (congrArg (fun a : G' ⟶ G' => x ≫ a.hom.hom) i.inv_hom_id).trans
          (Category.comp_id _)
      right_inv := fun x => by
        simp [Category.assoc]
        exact (congrArg (fun a : (b).obj G ⟶ (b).obj G => x ≫ a.hom.hom) i.hom_inv_id).trans
          (Category.comp_id _) }

theorem positiveEquiv_natural (i : (b).obj G ≅ G') (u : A ⟶ B)
    (x : (positive (k := λ₀) G').obj A) :
    positiveEquiv i B ((positive (k := λ₀) G').map u x) =
      (positive (k := κ) G).map ((res).map u) (positiveEquiv i A x) := by
  let : Algebra K A := Algebra.compHom A (algebraMap K L)
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  have := tower K A
  have := tower K B
  refine Eq.trans ?_ (Lie.affineBaseChangeEquiv_naturality (PowerSeries K) (PowerSeries L)
    G (discMap (k := λ₀) u) (x ≫ i.inv.hom.hom))
  exact congrArg (Lie.affineBaseChangeEquiv (PowerSeries K) (PowerSeries L) G (PowerSeries B))
    (Category.assoc _ x i.inv.hom.hom)

variable {f : G ⟶ H} {g : G' ⟶ H'} (e : DiscMapExtension f g)

theorem positiveEquiv_target (x : (positive (k := λ₀) G').obj A) :
    positiveEquiv e.target A (x ≫ g.hom.hom) =
      positiveEquiv e.source A x ≫ f.hom.hom := by
  let : Algebra K A := Algebra.compHom A (algebraMap K L)
  have := tower K A
  have he : g ≫ e.target.inv = e.source.inv ≫ (b).map f := by
    rw [Iso.comp_inv_eq, Category.assoc, e.comm, Iso.inv_hom_id_assoc]
  refine Eq.trans ?_ (Lie.affineBaseChangeEquiv_target (PowerSeries K) (PowerSeries L) f
    (A := PowerSeries A) (x ≫ e.source.inv.hom.hom))
  apply congrArg (Lie.affineBaseChangeEquiv (PowerSeries K) (PowerSeries L) H (PowerSeries A))
  change (x ≫ g.hom.hom) ≫ e.target.inv.hom.hom =
    (x ≫ e.source.inv.hom.hom) ≫ ((b).map f).hom.hom
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun a : G' ⟶ (b).obj H => x ≫ a.hom.hom) he

def pointEquiv (Q : GroupScheme (Spec κ)) (A : CommAlgCat.{u} L) :
    ((c).obj Q).affinePointFunctor.obj A ≃* Q.affinePointFunctor.obj ((res).obj A) := by
  letI : Algebra K A := Algebra.compHom A (algebraMap K L)
  have : IsScalarTower K L A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Lie.affineBaseChangeEquiv K L Q A

theorem pointEquiv_natural (u : A ⟶ B) (x : ((c).obj Q).affinePointFunctor.obj A) :
    pointEquiv Q B (((c).obj Q).affinePointFunctor.map u x) =
      Q.affinePointFunctor.map ((res).map u) (pointEquiv Q A x) := by
  let : Algebra K A := Algebra.compHom A (algebraMap K L)
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  have : IsScalarTower K L A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Lie.affineBaseChangeEquiv_naturality K L Q u.hom x

variable (P : PositiveQuotient f Q)

/-- The positive loop quotient map after extending coefficients. -/
def quotientMap : positive (k := λ₀) H' ⟶ ((c).obj Q).affinePointFunctor where
  app A := GrpCat.ofHom ((pointEquiv Q A).symm.toMonoidHom.comp
    ((P.q.app ((res).obj A)).hom.comp (positiveEquiv e.target A).toMonoidHom))
  naturality A B u := by
    ext x
    apply (pointEquiv Q B).injective
    change pointEquiv Q B ((pointEquiv Q B).symm
        (P.q.app _ (positiveEquiv e.target B ((positive (k := λ₀) H').map u x)))) =
      pointEquiv Q B (((c).obj Q).affinePointFunctor.map u ((pointEquiv Q A).symm
        (P.q.app _ (positiveEquiv e.target A x))))
    rw [pointEquiv_natural, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      positiveEquiv_natural]
    exact ConcreteCategory.congr_hom (P.q.naturality ((res).map u)) _

theorem pointEquiv_quotientMap (y : (positive (k := λ₀) H').obj A) :
    pointEquiv Q A ((e.quotientMap P).app A y) =
      P.q.app ((res).obj A) (positiveEquiv e.target A y) :=
  (pointEquiv Q A).apply_symm_apply _

private def algMapOfRingMap {S T : CommAlgCat.{u} K} (u : S →+* T)
    (h : ∀ x : K, u (algebraMap K S x) = algebraMap K T x) : S ⟶ T :=
  CommAlgCat.ofHom { u with commutes' := h }

private theorem overExtension {T : CommAlgCat.{u} K} (i : (res).obj A ⟶ T) :
    ∃ (B : CommAlgCat.{u} L) (j : A ⟶ B) (l : T ⟶ (res).obj B),
      i ≫ l = (res).map j ∧ (Function.Injective i.hom → Function.Injective j.hom) ∧
      (IsNoetherianRing T → IsNoetherianRing B) ∧
      (i.hom.toRingHom.FaithfullyFlat → j.hom.toRingHom.FaithfullyFlat) := by
  let : Algebra L T := (i.hom.toRingHom.comp (algebraMap L A)).toAlgebra
  let B := CommAlgCat.of L T
  let j : A ⟶ B := CommAlgCat.ofHom { i.hom.toRingHom with commutes' := fun _ => rfl }
  let l : T ⟶ (res).obj B := algMapOfRingMap (RingHom.id T) fun a => (i.hom.commutes a).symm
  exact ⟨B, j, l, by ext; rfl, id, id, id⟩

/-- Positive quotients extend over any extension of the coefficient field.
Both witness algebras inherit their larger field structure through the test algebra. -/
def extendQuotient : PositiveQuotient g ((c).obj Q) where
  q := e.quotientMap P
  kill A x := by
    apply (pointEquiv Q A).injective
    rw [pointEquiv_quotientMap, map_one]
    change P.q.app _ (positiveEquiv e.target A (x ≫ g.hom.hom)) = 1
    rw [positiveEquiv_target]
    exact P.kill _ _
  lift A y hy := by
    have h := congrArg (pointEquiv Q A) hy
    rw [pointEquiv_quotientMap, map_one] at h
    obtain ⟨T, i, hi, x, hx⟩ := P.lift _ _ h
    obtain ⟨B, j, l, hcomp, hj, _, _⟩ := overExtension i
    refine ⟨B, j, hj hi, (positiveEquiv e.source B).symm ((positive (k := κ) G).map l x), ?_⟩
    apply (positiveEquiv e.target B).injective
    rw [positiveEquiv_natural, ← hcomp, Functor.map_comp, GrpCat.comp_apply, ← hx]
    change positiveEquiv e.target B
      ((positiveEquiv e.source B).symm ((positive (k := κ) G).map l x) ≫ g.hom.hom) = _
    rw [positiveEquiv_target, MulEquiv.apply_symm_apply]
    exact Category.assoc _ x f.hom.hom
  cover A _ z := by
    obtain ⟨T, hT, i, hi, y, hy⟩ := P.cover _ (pointEquiv Q A z)
    obtain ⟨B, j, l, hcomp, _, hB, hj⟩ := overExtension i
    refine ⟨B, hB hT, j, hj hi, (positiveEquiv e.target B).symm
      ((positive (k := κ) H).map l y), ?_⟩
    apply (pointEquiv Q B).injective
    rw [pointEquiv_quotientMap, MulEquiv.apply_symm_apply, pointEquiv_natural,
      ← hcomp, Functor.map_comp, GrpCat.comp_apply, ← hy]
    exact ConcreteCategory.congr_hom (P.q.naturality l) y

open FppfTorsor

variable [IsCommMonObj G.X] [IsCommMonObj H.X]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [Smooth G.X.hom] [Smooth H.X.hom]
    [IsCommMonObj G'.X] [IsCommMonObj H'.X]
    [IsAffineHom G'.X.hom] [IsAffineHom H'.X.hom] [Smooth G'.X.hom] [Smooth H'.X.hom]
    (D : SmoothPicardKernel f)
    (hg : IsIso ((baseChange (Spec.algebraMap (PowerSeries L) (LaurentSeries L))).map g))

/-- The pullback of the smooth kernel group presents the Picard kernel
on the extended disc. -/
def extendKernel : SmoothPicardKernel g := by
  have := D.comm
  have := D.affine
  have := D.smooth
  have : IsAffine D.group.X.left := isAffine_of_isAffineHom D.group.X.hom
  have ha : IsAffineHom ((c).obj D.group).X.hom := by
    change IsAffineHom (Limits.pullback.snd D.group.X.hom (Spec.algebraMap K L))
    exact MorphismProperty.pullback_snd _ _ D.affine
  have hs : Smooth ((c).obj D.group).X.hom := by
    change Smooth (Limits.pullback.snd D.group.X.hom (Spec.algebraMap K L))
    exact MorphismProperty.pullback_snd _ _ D.smooth
  let P' := e.extendQuotient D.positiveQuotient
  let E := (P'.kernelPresentation hg (picardLaw (k := λ₀) G') _
    (isLoopMap_mapGroupOfTwists g)
    (grassmannianInjective (k := λ₀) G')
    (grassmannianInjective (k := λ₀) H')
    (localRepresentative (k := λ₀) G')
    (loopClassDescent (K := L) G')).some
  refine ⟨⟨(c).obj D.group, inferInstance, ha, inferInstance, E⟩, P', hs, ?_⟩
  rw [← e.lieColength_eq]
  exact (AffineWeil.dim_baseChange L D.group).trans D.dimension

omit [IsCommMonObj H.X] [IsCommMonObj H'.X] in
theorem extendKernel_group : (e.extendKernel D hg).group = (c).obj D.group := rfl

end DiscMapExtension

namespace SmoothPicardKernel

variable [IsCommMonObj G.X] [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [Smooth G.X.hom] [Smooth H.X.hom] {f : G ⟶ H} (D : SmoothPicardKernel f)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))

local instance pullAffine (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffineHom G.X.hom] : IsAffineHom ((b).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom _)
  exact MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

local instance pullSmooth (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [Smooth G.X.hom] : Smooth ((b).obj G).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom _)
  exact MorphismProperty.pullback_snd _ _ ‹Smooth G.X.hom›

variable (L) in
/-- The kernel for the pulled back disc homomorphism, using the original
kernel group extended to the new field. -/
def baseExtension : SmoothPicardKernel ((b).map f) :=
  let e : DiscMapExtension f ((b).map f) := ⟨Iso.refl _, Iso.refl _, by simp⟩
  e.extendKernel D (e.generic_iff.mp hf)

variable (k : Type u) [Field k] [Algebra k K] [FiniteDimensional k K] [Algebra.IsSeparable k K]
    (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

/-- The geometric factors of the restricted group are themselves smooth
kernel models on the discs indexed by the residue embeddings. -/
def geometricProduct :
    (baseChange (Spec.algebraMap k Ω)).obj (D.residueKernel k) ≅
      GroupScheme.pi (fun τ : K →ₐ[k] Ω =>
        letI := τ.toAlgebra
        (D.baseExtension Ω hf).group) :=
  D.residueKernelIso k Ω

end SmoothPicardKernel

end Langlands.GroupScheme.Loop
