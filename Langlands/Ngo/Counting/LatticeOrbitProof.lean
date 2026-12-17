import Langlands.Ngo.Counting.LatticeOrbit
import Langlands.GroupScheme.SchemeActionQuotientGeometry
import Langlands.GroupScheme.GenericKernelTorsionTriviality
import Langlands.AlgebraicGeometry.AlgebraicSpace.FiniteFieldPoints
import Langlands.AlgebraicGeometry.AlgebraicSpace.FieldSchemePoints
import Langlands.AbelianScheme.AlgClosedIsogenyPointLifting
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Freeness and the geometric fibres of a discrete quotient -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace LatticeOrbit

variable {k : Type u} [Field k]

/-- Only finitely many points over a fixed finite field land in a quasi-compact subset. -/
theorem finite_points_in_compact {Z : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType Z.hom] {F : Type u} [Field F] [Algebra k F] [Finite F]
    (s : Set Z.left) (hs : IsCompact s) (u₀ : (ringTest k F).left) :
    Set.Finite {p : ringTest k F ⟶ Z | p.left u₀ ∈ s} := by
  classical
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover
    (fun W : Z.left.affineOpens => ((W : Z.left.Opens) : Set Z.left))
    (fun W => W.1.isOpen) (fun z _ => by
      obtain ⟨W, hW, hz, -⟩ := exists_isAffineOpen_mem_and_subset
        (show z ∈ (⊤ : Z.left.Opens) from trivial)
      exact Set.mem_iUnion.2 ⟨⟨W, hW⟩, hz⟩)
  let V (W : Z.left.affineOpens) : Over (Spec (CommRingCat.of k)) := Over.mk (W.1.ι ≫ Z.hom)
  let i (W : Z.left.affineOpens) : V W ⟶ Z := Over.homMk W.1.ι
  have hfin (W : Z.left.affineOpens) :
      Set.Finite (Set.range fun p : ringTest k F ⟶ V W => p ≫ i W) := by
    have : IsAffine (V W).left := W.2
    have : LocallyOfFiniteType (V W).hom := by
      change LocallyOfFiniteType (W.1.ι ≫ Z.hom)
      infer_instance
    have : Finite (ringTest k F ⟶ V W) := FiniteFieldPoints.finite_ringPoint (V := V W) F
    exact Set.finite_range _
  refine (t.finite_toSet.biUnion (fun W _ => hfin W)).subset ?_
  intro p hp
  obtain ⟨W, hW, hz⟩ := Set.mem_iUnion₂.mp (ht hp)
  refine Set.mem_iUnion₂.mpr ⟨W, hW, ?_⟩
  have hr : Set.range p.left ⊆ Set.range W.1.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u, rfl⟩
    rw [Subsingleton.elim u u₀]
    exact hz
  let l := IsOpenImmersion.lift W.1.ι p.left hr
  have hl : l ≫ W.1.ι = p.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
  change l ≫ W.1.ι ≫ Z.hom = _
  rw [← Category.assoc, hl, Over.w]

open ActionStabilizer

variable {G : CommGroupScheme (Spec (CommRingCat.of k))}
  {X : Over (Spec (CommRingCat.of k))} {a : SchemeAction G.toGrp X}

/-- For a finite-field point of the group fixing a geometric point, the powers all
land in the image of the same quasi-compact geometric stabilizer. -/
private theorem finiteOrder_of_fixed [LocallyOfFiniteType G.X.hom]
    (ha : HasQuasiCompactGeometricStabilizers k G a)
    {F : Type u} [Field F] [Algebra k F] [Finite F]
    (t : ringTest k (AlgebraicClosure k) ⟶ ringTest k F)
    (x : ringTest k (AlgebraicClosure k) ⟶ X) (g : ringTest k F ⟶ G.X)
    (hg : a.act (t ≫ g) x = x) : IsOfFinOrder g := by
  let P := pullback (stabProj a).left x.left
  let j : P ⟶ G.X.left := pullback.fst (stabProj a).left x.left ≫ (stabGroup a).left
  have := ha x
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace
    (pullback.snd (stabProj a).left x.left)
  let z : (ringTest k (AlgebraicClosure k)).left := IsLocalRing.closedPoint (AlgebraicClosure k)
  have hfin := finite_points_in_compact (Z := G.X) (Set.range j)
    (isCompact_range j.continuous) (t.left z)
  apply finite_powers.mp
  refine hfin.subset ?_
  rintro _ ⟨n, rfl⟩
  have hn : a.act (t ≫ g ^ n) x = x := by
    rw [MonObj.comp_pow]
    induction n with
    | zero => rw [pow_zero, a.act_one]
    | succ n ih => rw [pow_succ, a.act_mul, hg, ih]
  let v := stabLift a (t ≫ g ^ n) x hn
  have hv : v.left ≫ (stabProj a).left = x.left :=
    congrArg CommaMorphism.left (stabLift_stabProj a _ _ hn)
  have hw : v.left ≫ (stabGroup a).left = (t ≫ g ^ n).left :=
    congrArg CommaMorphism.left (stabLift_stabGroup a _ _ hn)
  let l := pullback.lift v.left (𝟙 _) (hv.trans (Category.id_comp _).symm)
  have hl : l ≫ j = (t ≫ g ^ n).left := by
    unfold l j
    rw [pullback.lift_fst_assoc, hw]
  exact ⟨l z, congrArg (fun f => f z) hl⟩

variable (L : DiscreteSubgroup k G)

/-- A stabilizing element over a finite extension becomes trivial over the closure. -/
private theorem geometric_one [LocallyOfFiniteType G.X.hom]
    (ha : HasQuasiCompactGeometricStabilizers k G a)
    {F : Type u} [Field F] [Algebra k F] [Finite F]
    (t : ringTest k (AlgebraicClosure k) ⟶ ringTest k F)
    (x : ringTest k F ⟶ X) (d : ringTest k F ⟶ L.D.X)
    (hd : (a.restrict L.incl).act d x = x) : t ≫ d = 1 := by
  rw [SchemeAction.restrict_act] at hd
  have hg := finiteOrder_of_fixed ha t (t ≫ x) (d ≫ L.incl.hom.hom)
    (by rw [← a.naturality, hd])
  obtain ⟨n, hn, hpow⟩ := hg.exists_pow_eq_one
  have := L.mono
  have : IsMulTorsionFree (ringTest k (AlgebraicClosure k) ⟶ L.D.X) := L.torsionFree
  apply IsOfFinOrder.eq_one'
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  apply (cancel_mono L.incl.hom.hom).mp
  rw [MonObj.pow_comp, MonObj.one_comp, Category.assoc, ← MonObj.comp_pow, hpow, MonObj.comp_one]

/-- The unit section is open. Its inverse image under the stabilizer's group
projection contains every closed point, hence the whole stabilizer. -/
private theorem stabGroup_eq_one [Finite k] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType X.hom] (ha : HasQuasiCompactGeometricStabilizers k G a) :
    stabGroup (a.restrict L.incl) = 1 := by
  let b := a.restrict L.incl
  have := L.étale
  have : IsOpenImmersion η[L.D.X].left :=
    isOpenImmersion_of_etale_section L.D.X.hom _ (Over.w η[L.D.X])
  have : LocallyOfFiniteType (stab b).hom := by
    rw [← Over.w (stabProj b)]
    infer_instance
  apply eq_one_of_range_subset_unit
  rintro _ ⟨z, rfl⟩
  obtain ⟨w, hw, hzw⟩ := FieldSchemePoints.exists_closed_specialization (stab b).hom z
  apply (hzw.map (stabGroup b).left.continuous).mem_open η[L.D.X].left.isOpenEmbedding.isOpen_range
  let F := (stab b).left.residueField w
  let : Algebra k F := FieldSchemePoints.residueFieldAlgebra (stab b).hom w
  have : FiniteDimensional k F := FieldSchemePoints.residueField_finiteDimensional (stab b).hom w hw
  have : Finite F := Module.finite_of_finite k
  let t := ringTestMap k (IsAlgClosed.lift : F →ₐ[k] AlgebraicClosure k)
  let p : ringTest k F ⟶ stab b := Over.homMk ((stab b).left.fromSpecResidueField w)
    (Spec.map_preimage _).symm
  have h := geometric_one L ha t (p ≫ stabProj b) (p ≫ stabGroup b)
    (by rw [← b.naturality, act_stabGroup_stabProj])
  let u₀ : (ringTest k (AlgebraicClosure k)).left := IsLocalRing.closedPoint (AlgebraicClosure k)
  refine ⟨(ringTest k (AlgebraicClosure k)).hom u₀, ?_⟩
  have he := congrArg (fun f => f.left u₀) h.symm
  rw [Hom.one_def] at he
  change η[L.D.X].left ((ringTest k (AlgebraicClosure k)).hom u₀) =
    (stabGroup b).left ((stab b).left.fromSpecResidueField w (t.left u₀)) at he
  exact he.trans (congrArg (stabGroup b).left (Scheme.fromSpecResidueField_apply w (t.left u₀)))

private theorem free [Finite k] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType X.hom]
    (ha : HasQuasiCompactGeometricStabilizers k G a)
    (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ X) :
    Function.Injective (fun d : T ⟶ L.D.X => (a.restrict L.incl).act d x) := by
  let b := a.restrict L.incl
  intro d e h
  change b.act d x = b.act e x at h
  have he : b.act (e⁻¹ * d) x = x := by
    rw [b.act_mul, h, ← b.act_mul, inv_mul_cancel, b.act_one]
  have h₁ := stabLift_stabGroup b _ _ he
  rw [show stabGroup b = 1 from stabGroup_eq_one L ha, MonObj.comp_one] at h₁
  exact (inv_mul_eq_one.mp h₁.symm).symm

/-- The given coequalizer represents the canonical quotient. The local product
with the acting group then gives étaleness by descent on the target. -/
theorem quotient_geometry {S : Scheme.{u}} {A : GroupScheme S} {U Y : Over S}
    (b : SchemeAction A U) (hA : Etale A.X.hom)
    (hfree : ∀ (T : Over S) (x : T ⟶ U), Function.Injective (fun d : T ⟶ A.X => b.act d x))
    (π : U ⟶ Y) (hπ : IsFppfActionQuotient b ((schemeSheaf S).map π)) :
    Etale π.left ∧ Surjective π.left ∧ ∀ (T : Over S) (x y : T ⟶ U),
      x ≫ π = y ≫ π ↔ ∃! d : T ⟶ A.X, b.act d x = y := by
  obtain ⟨w, ⟨h⟩⟩ := hπ
  obtain ⟨w', ⟨h'⟩⟩ := b.quotientMap_isFppfActionQuotient
  let e := h.coconePointUniqueUpToIso h'
  have he : (schemeSheaf S).map π ≫ e.hom = b.quotientMap :=
    h.comp_coconePointUniqueUpToIso_hom h' WalkingParallelPair.one
  let R : b.QuotientRepresentation :=
    ⟨Y, π, (sheafToPresheaf (fppfTopology S) (Type (u + 1))).mapIso e,
      congrArg (fun f => f.hom) he⟩
  refine ⟨?_, R.surjective, fun T x y => ⟨R.existsUnique_act hfree x y, ?_⟩⟩
  · have : IsZariskiLocalAtTarget @Etale :=
      HasRingHomProperty.instIsZariskiLocalAtTarget _
    let :=
      instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
        @Etale
    exact R.classMap_property hfree (@Etale.{u}) hA
  · rintro ⟨d, rfl, -⟩
    exact (R.invariant d x).symm

end LatticeOrbit

/-- The restricted action is free on every test scheme. Each represented fppf
quotient is an étale surjection with simply transitive geometric fibres. -/
theorem latticeOrbit : LatticeOrbitStatement.{u} := by
  intro k _ _ G _ L X _ a ha
  have hfree := LatticeOrbit.free L ha
  refine ⟨hfree, ?_⟩
  intro Y π hπ
  obtain ⟨het, hsurj, horbit⟩ := LatticeOrbit.quotient_geometry
    (a.restrict L.incl) L.étale hfree π hπ
  refine ⟨het, hsurj, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := exists_point_lift_of_locallyOfFiniteType_surjective
      (K := AlgebraicClosure k) π.left y.left
    refine ⟨Over.homMk x ?_, Over.OverMorphism.ext hx⟩
    rw [← Over.w π]
    exact (Category.assoc x π.left Y.hom).symm.trans ((hx =≫ Y.hom).trans (Over.w y))
  · intro m n
    have := L.mono
    let i := affinePointsTarget L.D L.incl (CommAlgCat.of k (AlgebraicClosure k))
    have hi : Function.Injective i := fun _ _ h => (cancel_mono L.incl.hom.hom).mp h
    let e : (ringTest k (AlgebraicClosure k) ⟶ L.D.X) ≃ L.points :=
      (MonoidHom.ofInjective hi).toEquiv
    refine (horbit _ m n).trans (e.existsUnique_congr ?_)
    intro d
    exact iff_of_eq (congrArg (· = n) (a.restrict_act L.incl d m))

end Langlands.Ngo.Counting
