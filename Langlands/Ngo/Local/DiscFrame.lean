import Langlands.Ngo.CameralFixedChart
import Langlands.CommutativeAlgebra.HenselianSimpleRoots
import Langlands.CommutativeAlgebra.HenselianSections
import Langlands.AlgebraicGeometry.AlgebraicSpace.GaloisChartPoint
import Langlands.GroupScheme.Loop

/-! # Frames and invariant coordinates on a geometric disc -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.Ngo

variable {S : Scheme.{u}} {D : Type v} [Group D] (ρ : EtaleRightTorsor S D)
    {L : Type u} [Field L] (r : Spec (CommRingCat.of (PowerSeries L)) ⟶ S)

private theorem lift_closed {U : Scheme.{u}} (p : U ⟶ Spec (CommRingCat.of (PowerSeries L)))
    [Etale p] [IsSepClosed L] (a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (PowerSeries L)))
    (z : U) (hz : p z = a (IsLocalRing.closedPoint L)) :
    ∃ b : Spec (CommRingCat.of L) ⟶ U, b ≫ p = a := by
  let T := Over.mk (pullback.snd p a)
  have : Etale T.hom := inferInstanceAs (Etale (pullback.snd p a))
  have : Nonempty T.left := by
    obtain ⟨t, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := a) z
      (IsLocalRing.closedPoint L) hz
    exact ⟨t⟩
  obtain ⟨F, _, _, _, _, ⟨y⟩⟩ :=
    Langlands.AlgebraicGeometry.AlgebraicSpace.GaloisChartPoint.exists_separable_point T
  let j : F →ₐ[L] L := IsSepClosed.lift
  let b := Spec.map (CommRingCat.ofHom j.toRingHom) ≫ y.left
  have hy : y.left ≫ pullback.snd p a = Spec.map (CommRingCat.ofHom (algebraMap L F)) := Over.w y
  have hb : b ≫ pullback.snd p a = 𝟙 _ := by
    unfold b
    rw [Category.assoc, hy, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact j.commutes x
  exact ⟨b ≫ pullback.fst p a, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hb, Category.id_comp]⟩

/-- A frame exists on the entire power series disc over a separably closed field. -/
theorem EtaleRightTorsor.nonempty_discFrame [IsSepClosed L] :
    Nonempty (ρ.F.obj (op (Over.mk r))) := by
  let : Algebra (PowerSeries L) L := PowerSeries.constantCoeff.toAlgebra
  have hs : Function.Surjective (algebraMap (PowerSeries L) L) :=
    fun x => ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  let a := Spec.algebraMap (PowerSeries L) L
  obtain ⟨𝒰, h⟩ := ρ.locally_nonempty
  let 𝒱 : Scheme.Cover.{u} (Scheme.precoverage @Etale) (Spec (CommRingCat.of (PowerSeries L))) := 𝒰.pullback₁ r
  obtain ⟨i, z, hz⟩ := 𝒱.exists_eq (a (IsLocalRing.closedPoint L))
  have : Etale (𝒱.f i) := 𝒱.map_prop i
  obtain ⟨b, hb⟩ := lift_closed (𝒱.f i) a z hz
  obtain ⟨σ, hσ, -⟩ := Langlands.CommutativeAlgebra.HenselianSections.exists_section_of_smooth_of_surjective
    hs (𝒱.f i) b hb
  let v : Over.mk r ⟶ Over.mk (𝒰.f i) := Over.homMk (σ ≫ 𝒰.pullbackHom r i) (by
    change (σ ≫ 𝒰.pullbackHom r i) ≫ 𝒰.f i = r
    rw [Category.assoc, 𝒰.pullbackHom_map r i, ← Category.assoc]
    exact (congrArg (· ≫ r) hσ).trans (Category.id_comp _))
  exact (h i).map (ρ.F.map v.op)

/-- A chosen geometric disc frame. -/
def EtaleRightTorsor.discFrame [IsSepClosed L] : ρ.F.obj (op (Over.mk r)) :=
  (ρ.nonempty_discFrame r).some

namespace Cameral.FixedChart

variable {ρ r} {k : Type u} [Field k] [Algebra k L] {f : S ⟶ Spec (CommRingCat.of k)}
  {I : Type w} [Finite I] {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum I X Y} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  (s : ρ.F.obj (op (Over.mk r))) (c : Over.mk r ⟶ A.base.bundle)
  (hr : r ≫ f = Spec.algebraMap k (PowerSeries L))

/-- Parameter on the split base in the selected frame of the disc. -/
def discParam (hr : r ≫ f = Spec.algebraMap k (PowerSeries L)) :
    toralInvariants k P →ₐ[k] PowerSeries L where
  toRingHom := (Spec.preimage (param s c)).hom
  commutes' x := by
    have h : CommRingCat.ofHom (algebraMap k (toralInvariants k P)) ≫
        Spec.preimage (param s c) = CommRingCat.ofHom (algebraMap k (PowerSeries L)) := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      erw [Spec.map_preimage]
      exact (Over.w (((Over.mapPullbackAdj f).homEquiv (Over.mk r) _).symm
        ((A.base.chart s).symm c))).trans hr
    exact congrArg (fun g => g.hom x) h

theorem discParam_spec : param s c = Spec.map (CommRingCat.ofHom (discParam s c hr).toRingHom) :=
  (Spec.map_preimage _).symm

omit [Algebra k L] in
theorem regular_param : c.left ⁻¹ᵁ A.regular = (param s c) ⁻¹ᵁ toralRegular k P := by
  have h := A.regular_chart s ((A.base.chart s).symm c)
  rw [Equiv.apply_symm_apply] at h
  exact h

local notation "puncture" => Spec.algebraMap (PowerSeries L) (LaurentSeries L)

theorem discParam_regular (hg : (puncture ≫ c.left) ⁻¹ᵁ A.regular = ⊤) :
    discParam s c hr (rootDiscriminant k P) ≠ 0 := by
  rw [Scheme.Hom.comp_preimage, regular_param s c, discParam_spec s c hr] at hg
  let x : PrimeSpectrum (LaurentSeries L) := ⟨⊥, Ideal.isPrime_bot⟩
  have hx : x ∈ puncture ⁻¹ᵁ (Spec.map (CommRingCat.ofHom (discParam s c hr).toRingHom) ⁻¹ᵁ
      toralRegular k P) := by rw [hg]; trivial
  change algebraMap (PowerSeries L) (LaurentSeries L) (discParam s c hr (rootDiscriminant k P)) ∉
    (⊥ : Ideal (LaurentSeries L)) at hx
  intro h
  exact hx (by rw [h, map_zero]; exact Ideal.zero_mem _)

end Cameral.FixedChart
end Langlands.Ngo
