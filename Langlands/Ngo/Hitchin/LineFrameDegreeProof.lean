import Langlands.Ngo.Hitchin.LineFrameDescent
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks

/-! # The degree of a homogeneous section from its series on discs -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.SchemeModule Langlands.SchemeModule.RigidifiedModule
open scoped AlgebraicGeometry.Scheme.Modules CategoryTheory.MonoidalCategory
namespace Langlands.Ngo.Hitchin
namespace LineFrameSection
local notation "pb" => Scheme.Modules.pullback

variable {k K : Type u} [Field k] [Field K] {X : Over (Spec (.of k))}
  {t : Spec (.of K) ⟶ Spec (.of k)} {D : LineBundle X.left} {n : ℕ}

private abbrev disc (d : FormalDisc X t) : Spec (.of (PowerSeries K)) ⟶ Limits.pullback X.hom t :=
  d.map ≫ (pullbackSymmetry t X.hom).hom

private lemma switch (F : LineFrameSection D (family X (Over.mk t)) n)
    [SheafOfModules.IsInvertible (tensorPow D.obj n)] :
    ∃ ψ : 𝟙_ (Limits.pullback X.hom t).Modules ⟶ (pb (pullback.fst X.hom t)).obj (tensorPow D.obj n),
      ∀ (d : FormalDisc X t) (e : LineFrame D (Over.mk d.toCurve)),
        discIdeal (disc d) ψ.zeroLocus = Ideal.span {F.series d e} := by
  obtain ⟨φ, hφ⟩ := F.exists_zero_ideal
  let Y := family X (Over.mk t)
  let M := tensorPow D.obj n
  let i := pullbackSymmetry t X.hom
  let l := pullbackUnitIso i.inv
  let r := compIso i.inv Y.hom (pullback.fst X.hom t) (pullbackSymmetry_inv_comp_snd _ _) M
  let ψ := l.inv ≫ (pb i.inv).map φ ≫ r.hom
  have : SheafOfModules.IsInvertible.{u,u,u} (structureModule Y.left) :=
    Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (𝟙_ Y.left.Modules)
  have : SheafOfModules.IsInvertible.{u,u,u} ((pb Y.hom).obj M) := .pullback inferInstance
  have hz : φ.zeroLocus.comap i.inv = ψ.zeroLocus := by
    rw [Scheme.Modules.Hom.comap_zeroLocus]
    refine Scheme.Modules.Hom.zeroLocus_eq_of_arrowIso _ _ (Arrow.isoMk l r ?_)
    simp [ψ]
  refine ⟨ψ, fun d e => ?_⟩
  rw [← hz, ← hφ]
  unfold discIdeal disc
  rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, show (pullbackSymmetry t X.hom).hom ≫
    i.inv = 𝟙 _ from i.hom_inv_id]
  erw [Category.comp_id]

private def points [IsProper X.hom] [IsAlgClosed K] :
    (Over.mk t ⟶ X) ≃ closedPoints ↥(Limits.pullback X.hom t : Scheme) :=
  Equiv.trans (show (Over.mk t ⟶ X) ≃ {p : Spec (.of K) ⟶ Limits.pullback X.hom t //
      p ≫ pullback.snd X.hom t = 𝟙 _} from {
    toFun x := ⟨pullback.lift (f := X.hom) (g := t) x.left (𝟙 (Spec (.of K)))
        (x.w.trans (Category.id_comp t).symm),
      pullback.lift_snd _ _ _⟩
    invFun p := Over.homMk (p.val ≫ pullback.fst X.hom t) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, p.property]
      exact Category.id_comp t)
    left_inv x := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    right_inv p := Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
      ((pullback.lift_snd _ _ _).trans p.property.symm)) })
    (pointEquivClosedPoint (pullback.snd X.hom t))

private lemma disc_centre [IsProper X.hom] [IsAlgClosed K] (d : FormalDisc X t)
    (x : Over.mk t ⟶ X) (h : d.point = x.left) :
    disc d (closedPoint (PowerSeries K)) = (points x).val := by
  have he : JetLifting.centre d =
      pullback.lift (f := X.hom) (g := t) x.left (𝟙 (Spec (.of K)))
        (x.w.trans (Category.id_comp t).symm) := by
    apply pullback.hom_ext
    · rw [JetLifting.centre_toCurve, pullback.lift_fst, h]
    · rw [JetLifting.centre_over, pullback.lift_snd]
  have hcc : closedPoint (PowerSeries K) = Spec.map (CommRingCat.ofHom
      (PowerSeries.constantCoeff (R := K))) (closedPoint K) := by
    apply PrimeSpectrum.ext
    change maximalIdeal (PowerSeries K) = Ideal.comap PowerSeries.constantCoeff (maximalIdeal K)
    rw [maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, PowerSeries.ker_coeff_eq_max_ideal]
  rw [hcc]
  exact congrArg (fun f : Spec (.of K) ⟶ Limits.pullback X.hom t => f (closedPoint K)) he

private lemma section_degree [IsAlgClosed K] {C : Scheme.{u}} (p : C ⟶ Spec (.of K))
    [IsProper p] [SmoothOfRelativeDimension 1 p] [IsIntegral C] [IsNoetherian C]
    {M : C.Modules} [SheafOfModules.IsInvertible M] (ψ : 𝟙_ C.Modules ⟶ M) (hψ : ψ ≠ 0) :
    letI : C.Over (Spec (.of K)) := ⟨p⟩
    ∃ E : closedPoints C →₀ ℕ, ψ.zeroLocus = Scheme.Divisor.idealSheaf E ∧
      (∑ x ∈ E.support, (E x : ℤ)) = Scheme.Modules.degree K M := by
  let : C.Over (Spec (.of K)) := ⟨p⟩
  have : IsProper (C ↘ Spec (.of K)) := ‹IsProper p›
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of K)) := ‹SmoothOfRelativeDimension 1 p›
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (𝟙_ C.Modules)
  have hi := Scheme.Modules.Hom.isInvertible_zeroLocus hψ
  obtain ⟨E, he⟩ := hi.exists_eq_idealSheaf p
  obtain ⟨e⟩ := ψ.nonempty_iso_dual_toModules_tensorObj hi
  refine ⟨E, he, ?_⟩
  rw [Scheme.Modules.degree_congr K (e ≪≫ ρ_ _), he,
    Scheme.Divisor.degree_dual_toModules_idealSheaf, Finsupp.sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Scheme.degreeOver_eq_one_of_isAlgClosed x.property, Nat.cast_one, mul_one]

private lemma sum_support {A B : Type u} (f : A ≃ B) (E : B →₀ ℕ) (S : Finset A)
    (w : A → ℕ) (hw : ∀ x, w x = E (f x)) (hS : ∀ x, x ∈ S ↔ 0 < w x) :
    ((∑ x ∈ S, w x : ℕ) : ℤ) = ∑ y ∈ E.support, (E y : ℤ) := by
  classical
  have hmem (x : A) : x ∈ S ↔ f x ∈ E.support := by
    rw [hS, hw, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]
  rw [Nat.cast_sum]
  refine Finset.sum_bij (fun x _ => f x) (fun x h => (hmem x).mp h)
    (fun _ _ _ _ h => f.injective h) ?_ (fun x _ => congrArg Nat.cast (hw x))
  intro y hy
  exact ⟨f.symm y, (hmem _).mpr (by simpa only [Equiv.apply_symm_apply] using hy), f.apply_symm_apply _⟩

end LineFrameSection

open LineFrameSection

/-- Sum of the orders of a nonzero homogeneous section on the geometric fibre. -/
theorem lineFrameDegree : LineFrameDegreeStatement.{u} := by
  intro k _ X _ _ _ K _ _ t D n F s S hs hn hS
  obtain ⟨φ, rfl⟩ : ∃ φ : k →+* K, Spec.map (CommRingCat.ofHom φ) = t :=
    ⟨(Spec.preimage t).hom, Spec.map_preimage t⟩
  let : Algebra k K := φ.toAlgebra
  let t := Spec.map (CommRingCat.ofHom φ)
  let C := Limits.pullback X.hom t
  let p := pullback.snd X.hom t
  let : C.Over (Spec (.of K)) := ⟨p⟩
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have : IsIntegral C := Langlands.AlgebraicGeometry.isIntegral_of_smooth_geometricallyConnected p
  have : IsNoetherian C := stacks_isNoetherian_of_locallyOfFiniteType p
  let L : LineBundle X.left := ⟨_, tensorPow_isLocallyFreeRankOne X.left D n⟩
  have : Scheme.Modules.IsInvertible (tensorPow D.obj n) := Curve.invertible X L
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (tensorPow D.obj n)
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible
    ((Scheme.Modules.pullback (pullback.fst X.hom t)).obj (tensorPow D.obj n))
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (𝟙_ C.Modules)
  obtain ⟨ψ, hψ⟩ := F.switch
  have hne : ψ ≠ 0 := by
    intro hz
    have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace p
    obtain ⟨z, -, hcl⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := C))
      isClosed_univ.isLocallyClosed
    let x := (points (X := X) (t := t)).symm ⟨z, hcl⟩
    obtain ⟨d, -, e, he⟩ := hs x
    have hb := hψ d e
    rw [he, (Scheme.Modules.Hom.zeroLocus_eq_bot_iff ψ).mpr hz] at hb
    apply hn x
    exact Ideal.span_singleton_eq_bot.mp (by simpa [discIdeal] using hb.symm)
  obtain ⟨E, he, hd⟩ := section_degree p ψ hne
  have hw (x : Over.mk t ⟶ X) : (s x).order.toNat = E (points x) := by
    obtain ⟨d, hx, e, hsx⟩ := hs x
    have h : IsClosedImmersion (JetLifting.inc K 2 ≫ disc d) := by
      have : IsClosedImmersion (JetLifting.inc K 2 ≫ d.map) := d.isClosedImmersion 2
      rw [disc, ← Category.assoc]
      infer_instance
    apply order_of_span
    rw [← hsx, ← hψ, he, discIdeal_divisor _ h _ (disc_centre d x hx)]
  refine (sum_support points E S _ hw hS).trans (hd.trans ?_)
  exact (Curve.degree_extend X L K).trans (JetLifting.power_degree D n)

end Langlands.Ngo.Hitchin
