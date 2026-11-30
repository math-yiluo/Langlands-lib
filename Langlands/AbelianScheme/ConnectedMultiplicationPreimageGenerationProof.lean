import Langlands.AbelianScheme.ConnectedMultiplicationPreimageGenerationStatement
import Langlands.AbelianScheme.Tate.PrimeToCharacteristicTorsionDensity
import Langlands.AbelianScheme.AlgClosedIsogenyPoints
import Langlands.AbelianScheme.FieldMultiplicationFiniteEtale
import Langlands.AbelianScheme.KernelBaseChange
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Curves with geometrically connected multiplication preimages generate -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

namespace ConnectedMultiplicationPreimage

section Lifting

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- A point valued in an algebraically closed field whose image lies in the image of a
morphism locally of finite type lifts through that morphism. -/
theorem exists_lift_of_mem_range {X Y : Scheme.{u}} (g : X ⟶ Y) [LocallyOfFiniteType g]
    (x : Spec (CommRingCat.of K) ⟶ Y) (hx : x default ∈ Set.range g) :
    ∃ a : Spec (CommRingCat.of K) ⟶ X, a ≫ g = x := by
  obtain ⟨w, hw⟩ := hx
  have : Surjective (pullback.snd g x) := by
    refine ⟨fun z => ?_⟩
    have hz : g w = x z := by rw [Subsingleton.elim z default]; exact hw
    obtain ⟨y, -, hy⟩ := Scheme.Pullback.exists_preimage_pullback w z hz
    exact ⟨y, hy⟩
  obtain ⟨a, ha⟩ :=
    Langlands.exists_point_lift_of_locallyOfFiniteType_surjective (pullback.snd g x) (𝟙 _)
  refine ⟨a ≫ pullback.fst g x, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, ha, Category.id_comp]

end Lifting

section ImagePoints

variable {K : Type u} [Field K] [IsAlgClosed K] {S : Scheme.{u}}
  {A B : AbelianScheme S} (f : B ⟶ A) (s : Spec (CommRingCat.of K) ⟶ S)

/-- A point of `A` over `s : Spec K ⟶ S` lies in the image of the points of `B` under a
homomorphism `f : B ⟶ A` exactly when its underlying point of `A` lies in the image of the
underlying morphism of schemes. -/
theorem mem_range_pointsHom_iff [LocallyOfFiniteType (hom f)] (x : Over.mk s ⟶ A.X) :
    x ∈ (GroupScheme.pointsHom (groupHom f) (Over.mk s)).range ↔
      x.left (default : Spec (CommRingCat.of K)) ∈ Set.range (hom f) := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.left (default : Spec (CommRingCat.of K)), by simp [GroupScheme.pointsHom]⟩
  · intro hx
    obtain ⟨a, ha⟩ := exists_lift_of_mem_range (hom f) x.left hx
    have hw : a ≫ B.X.hom = (Over.mk s).hom := by
      rw [← Over.w (groupHom f).hom.hom, ← Category.assoc]
      change (a ≫ hom f) ≫ A.X.hom = s
      rw [ha]
      exact Over.w x
    refine ⟨Over.homMk a hw, ?_⟩
    exact Over.OverMorphism.ext ha

/-- Points over `s` in the image of a homomorphism are divisible inside the image, by every
natural number that is nonzero in the algebraically closed field. -/
theorem exists_pow_eq_of_mem_range_pointsHom (m : ℕ) (hm : (m : K) ≠ 0)
    {x : Over.mk s ⟶ A.X} (hx : x ∈ (GroupScheme.pointsHom (groupHom f) (Over.mk s)).range) :
    ∃ h ∈ (GroupScheme.pointsHom (groupHom f) (Over.mk s)).range, h ^ m = x := by
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨b', hb'⟩ := algClosedPointDivisibility S B K s m hm b
  exact ⟨_, ⟨b', rfl⟩, by rw [← map_pow, hb']⟩

end ImagePoints

section Difference

variable {K : Type u} [Field K] {S C : Scheme.{u}}
  {A B : AbelianScheme S} (f : B ⟶ A) (s : Spec (CommRingCat.of K) ⟶ S)
  (c : C ⟶ S) (i : C ⟶ A.X.left) (hi : i ≫ A.X.hom = c)

/-- The point `i(P)` of `A` over `s` attached to a point `P` of `C` over `s`. -/
def curvePoint (P : Spec (CommRingCat.of K) ⟶ C) (hP : P ≫ c = s) : Over.mk s ⟶ A.X :=
  Over.homMk (P ≫ i) (by rw [Category.assoc, hi, hP]; rfl)

@[simp]
theorem curvePoint_left (P : Spec (CommRingCat.of K) ⟶ C) (hP : P ≫ c = s) :
    (curvePoint s c i hi P hP).left = P ≫ i := rfl

/-- If the difference map of the curve factors through `f`, then the difference
`i(P₁) - i(P₂)` of two points over `s` lies in the image of the points of `B`. -/
theorem curvePoint_div_mem (ψ : pullback c c ⟶ B.X.left)
    (hψ : ψ ≫ hom f = curveDifference A c i hi)
    (P₁ P₂ : Spec (CommRingCat.of K) ⟶ C) (h₁ : P₁ ≫ c = s) (h₂ : P₂ ≫ c = s) :
    curvePoint s c i hi P₁ h₁ / curvePoint s c i hi P₂ h₂ ∈
      (GroupScheme.pointsHom (groupHom f) (Over.mk s)).range := by
  let d : Spec (CommRingCat.of K) ⟶ pullback c c := pullback.lift P₁ P₂ (h₁.trans h₂.symm)
  let δ : Over.mk s ⟶ Over.mk (pullback.fst c c ≫ c) :=
    Over.homMk d (by simp [d, h₁])
  have hfirst : δ ≫ curveFirstPoint A c i hi = curvePoint s c i hi P₁ h₁ := by
    ext
    simp [δ, d, curveFirstPoint]
  have hsecond : δ ≫ curveSecondPoint A c i hi = curvePoint s c i hi P₂ h₂ := by
    ext
    simp [δ, d, curveSecondPoint]
  have hdiff : curvePoint s c i hi P₁ h₁ / curvePoint s c i hi P₂ h₂ =
      δ ≫ (curveFirstPoint A c i hi / curveSecondPoint A c i hi) := by
    rw [GrpObj.comp_div, hfirst, hsecond]
  have hw : (d ≫ ψ) ≫ B.X.hom = (Over.mk s).hom := by
    rw [← Over.w (groupHom f).hom.hom]
    change d ≫ (ψ ≫ hom f) ≫ A.X.hom = s
    rw [hψ, curveDifference_comp_hom]
    simp [d, h₁]
  refine ⟨Over.homMk (d ≫ ψ) hw, ?_⟩
  rw [hdiff]
  apply Over.OverMorphism.ext
  change (d ≫ ψ) ≫ hom f = d ≫ curveDifference A c i hi
  rw [Category.assoc, hψ]

end Difference

section Density

variable {K : Type u} [Field K] [IsAlgClosed K] {S : Scheme.{u}}

/-- If `s : Spec K ⟶ S` is surjective, `K` is algebraically closed and the prime `ℓ` is
nonzero in `K`, then for every closed subset `Z` of an abelian scheme `A` over `S` other than
the whole space there is an `ℓ`-power torsion point of `A` over `s` whose underlying point
lies outside `Z`. -/
theorem exists_torsion_point_not_mem (A : AbelianScheme S) (s : Spec (CommRingCat.of K) ⟶ S)
    [Surjective s] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (Z : Set A.X.left)
    (hZ : IsClosed Z) (hZ' : Z ≠ Set.univ) :
    ∃ (m : ℕ) (t : Over.mk s ⟶ A.X), t ^ (ℓ ^ m) = 1 ∧ t.left (default : Spec (CommRingCat.of K)) ∉ Z := by
  let AK := (baseChange s).obj A
  let pr : pullback A.X.hom s ⟶ A.X.left := pullback.fst A.X.hom s
  have hopen : IsOpen (pr ⁻¹' Z)ᶜ := (hZ.preimage pr.continuous).isOpen_compl
  obtain ⟨z, hz⟩ : ∃ z, z ∉ Z := by
    by_contra h
    push Not at h
    exact hZ' (Set.eq_univ_of_forall h)
  obtain ⟨w, rfl⟩ := pr.surjective z
  obtain ⟨x, hxL, hxU⟩ :=
    (Tate.PrimePowerTorsion.dense_locus_of_ne_zero AK ℓ hℓ).exists_mem_open hopen ⟨w, hz⟩
  obtain ⟨m, s', hs', rfl⟩ := hxL
  let t₀ := GroupScheme.baseChangePointsEquiv s A.toGrp (Over.mk (𝟙 _)) s'
  let e : Over.mk s ⟶ (Over.map s).obj (Over.mk (𝟙 (Spec (CommRingCat.of K)))) :=
    Over.homMk (𝟙 _) (by simp)
  refine ⟨m, e ≫ t₀, ?_, ?_⟩
  · rw [← MonObj.comp_pow]
    change e ≫ GroupScheme.baseChangePointsEquiv s A.toGrp (Over.mk (𝟙 _)) s' ^ (ℓ ^ m) = 1
    rw [← map_pow, hs', map_one, MonObj.comp_one]
  · have hleft : (e ≫ t₀).left = s'.left ≫ pr := by
      simp [t₀, e, pr]
    rw [hleft, Scheme.Hom.comp_apply]
    exact hxU

end Density

/-- A morphism from the spectrum of a field to the spectrum of a field is surjective. -/
theorem surjective_spec_field {k K : Type u} [Field k] [Field K]
    (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) : Surjective s :=
  ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩

/-- Every field has a prime that is nonzero in it. -/
theorem exists_prime_cast_ne_zero (k : Type u) [Field k] :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 := by
  obtain ⟨ℓ, hℓgt, hℓp⟩ := Nat.exists_infinite_primes (ringChar k + 1)
  refine ⟨ℓ, hℓp, ?_⟩
  rw [ne_eq, CharP.cast_eq_zero_iff k (ringChar k)]
  intro hdvd
  rcases (Nat.dvd_prime hℓp).mp hdvd with h | h
  · exact CharP.ringChar_ne_one h
  · omega

end ConnectedMultiplicationPreimage

open ConnectedMultiplicationPreimage

/-- A curve on an abelian variety whose preimages under multiplication by integers prime to
the characteristic are geometrically connected generates the abelian variety. -/
theorem connectedMultiplicationPreimageGeneration :
    ConnectedMultiplicationPreimageGenerationStatement.{u} := by
  intro k _ A C c i hi hcurve hconn B f ψ hψ
  -- The image of `f` is closed.
  have hBA : hom f ≫ A.X.hom = B.X.hom := Over.w (groupHom f).hom.hom
  have : IsProper (hom f ≫ A.X.hom) := by rw [hBA]; infer_instance
  have : IsProper (hom f) := IsProper.of_comp _ A.X.hom
  set Z := Set.range (hom f) with hZdef
  have hZ : IsClosed Z := (hom f).isClosedMap.isClosed_range
  refine ⟨?_⟩
  by_contra hns
  have hZ' : Z ≠ Set.univ := fun h => hns (Set.range_eq_univ.mp h)
  -- Points over an algebraic closure.
  let K := AlgebraicClosure k
  let s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : Surjective s := surjective_spec_field s
  have hcast : ∀ n : ℕ, (n : k) ≠ 0 → (n : K) ≠ 0 := fun n hn => by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr hn
  let Hs := (GroupScheme.pointsHom (groupHom f) (Over.mk s)).range
  have hmem : ∀ x : Over.mk s ⟶ A.X, x ∈ Hs ↔ x.left (default : Spec (CommRingCat.of K)) ∈ Z :=
    fun x => mem_range_pointsHom_iff f s x
  -- A torsion point outside the image.
  obtain ⟨ℓ, hℓp, hℓ⟩ := exists_prime_cast_ne_zero k
  have : Fact ℓ.Prime := ⟨hℓp⟩
  obtain ⟨m, t', ht', ht'Z⟩ :=
    exists_torsion_point_not_mem A s ℓ (hcast ℓ hℓ) Z hZ hZ'
  set n := ℓ ^ m with hndef
  have hn : (n : k) ≠ 0 := by
    rw [hndef, Nat.cast_pow]
    exact pow_ne_zero _ hℓ
  have hnK : (n : K) ≠ 0 := hcast n hn
  have ht'H : t' ∉ Hs := fun h => ht'Z ((hmem t').mp h)
  -- Multiplication by `n` on points.
  let mulN := GroupScheme.multiplication A.toGrp (n : ℤ)
  have hpowN : ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ A.X),
      x ≫ mulN.hom.hom = x ^ n := fun T x => by
    rw [GroupScheme.points_multiplication]
    exact zpow_natCast x n
  have hiso := multiplication_isIsogeny_of_ne_zero A n hn
  have : IsFinite mulN.hom.hom.left := hiso.1
  have hfinT : Set.Finite {t : Over.mk s ⟶ A.X | t ^ n = 1} := by
    have := hiso.finite_ker_pointsHom s
    refine (Set.toFinite ((GroupScheme.pointsHom mulN (Over.mk s)).ker : Set _)).subset ?_
    intro t ht
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    exact (hpowN _ t).trans ht
  -- Points of the curve and of the abelian variety.
  have : Smooth c := hcurve.1.smooth
  have : GeometricallyConnected c := hcurve.2.2
  obtain ⟨P₀, hP₀⟩ := Langlands.exists_point_lift_of_locallyOfFiniteType_surjective c s
  let a₀ := curvePoint s c i hi P₀ hP₀
  obtain ⟨x₀, hx₀⟩ := algClosedPointDivisibility _ A K s n hnK a₀
  -- The geometric preimage of the curve.
  let g := hom (multiplication A (n : ℤ))
  let q := pullback.snd g i ≫ c
  have : GeometricallyConnected q := hconn n hn
  let pY : pullback q s ⟶ Spec (CommRingCat.of K) := pullback.snd q s
  have : ConnectedSpace ↥(pullback q s) :=
    GeometricallyConnected.connectedSpace_of_subsingleton pY
  have : LocallyOfFiniteType g := (inferInstance : LocallyOfFiniteType mulN.hom.hom.left)
  have : LocallyOfFiniteType pY := inferInstance
  have : JacobsonSpace ↥(pullback q s) := LocallyOfFiniteType.jacobsonSpace pY
  let X : pullback q s ⟶ A.X.left := pullback.fst q s ≫ pullback.fst g i
  let P : pullback q s ⟶ C := pullback.fst q s ≫ pullback.snd g i
  have hXg : X ≫ g = P ≫ i := by simp [X, P, pullback.condition]
  have hPc : P ≫ c = pY ≫ s := by
    simp only [P, pY, Category.assoc]
    exact pullback.condition
  have hgA : g ≫ A.X.hom = A.X.hom := Over.w mulN.hom.hom
  have hXA : X ≫ A.X.hom = pY ≫ s := by
    rw [← hgA, ← Category.assoc, hXg, Category.assoc, hi, hPc]
  let T : Over (Spec (CommRingCat.of k)) := Over.mk (pY ≫ s)
  let Xt : T ⟶ A.X := Over.homMk X hXA
  let π : T ⟶ Over.mk s := Over.homMk pY rfl
  let Φ : (Over.mk s ⟶ A.X) → (T ⟶ A.X) := fun t => Xt / (π ≫ x₀) / (π ≫ t)
  let V : (Over.mk s ⟶ A.X) → Set ↥(pullback q s) := fun t => (Φ t).left ⁻¹' Z
  have hV : ∀ t, IsClosed (V t) := fun t => hZ.preimage (Φ t).left.continuous
  -- Membership of a point valued in `K` in `V t`.
  have key : ∀ (y : Spec (CommRingCat.of K) ⟶ pullback q s) (_ : y ≫ pY = 𝟙 _)
      (u : Over.mk s ⟶ A.X) (_ : u.left = y ≫ X) (t : Over.mk s ⟶ A.X),
      y default ∈ V t ↔ u / x₀ / t ∈ Hs := by
    intro y hy u hu t
    let σ : Over.mk s ⟶ T := Over.homMk y (by
      change y ≫ pY ≫ s = s
      rw [← Category.assoc, hy, Category.id_comp])
    have hσπ : σ ≫ π = 𝟙 _ := by
      apply Over.OverMorphism.ext
      exact hy
    have hσX : σ ≫ Xt = u := by
      apply Over.OverMorphism.ext
      exact hu.symm
    have hσΦ : σ ≫ Φ t = u / x₀ / t := by
      simp only [Φ, GrpObj.comp_div, ← Category.assoc, hσπ, Category.id_comp, hσX]
    rw [hmem, ← hσΦ]
    exact Iff.rfl
  -- Every point valued in `K` lies in some `V t` with `t` torsion.
  have cover : ∀ (y : Spec (CommRingCat.of K) ⟶ pullback q s) (_ : y ≫ pY = 𝟙 _)
      (u : Over.mk s ⟶ A.X) (_ : u.left = y ≫ X),
      ∃ t : Over.mk s ⟶ A.X, t ^ n = 1 ∧ u / x₀ / t ∈ Hs := by
    intro y hy u hu
    have hP₁ : (y ≫ P) ≫ c = s := by
      rw [Category.assoc, hPc, ← Category.assoc, hy, Category.id_comp]
    have hun : u ^ n = curvePoint s c i hi (y ≫ P) hP₁ := by
      rw [← hpowN]
      apply Over.OverMorphism.ext
      change u.left ≫ g = (y ≫ P) ≫ i
      rw [hu, Category.assoc, hXg, Category.assoc]
      simp [P]
    have hdiv : (u / x₀) ^ n ∈ Hs := by
      rw [div_pow, hun, hx₀]
      exact curvePoint_div_mem f s c i hi ψ hψ _ _ hP₁ hP₀
    obtain ⟨h, hh, hhn⟩ := exists_pow_eq_of_mem_range_pointsHom f s n hnK hdiv
    refine ⟨u / x₀ / h, ?_, ?_⟩
    · rw [div_pow, hhn, div_self']
    · rw [div_div_self']
      exact hh
  -- The two halves.
  let T₁ : Set (Over.mk s ⟶ A.X) := {t | t ^ n = 1 ∧ t ∈ Hs}
  let T₂ : Set (Over.mk s ⟶ A.X) := {t | t ^ n = 1 ∧ t ∉ Hs}
  let W₁ := ⋃ t ∈ T₁, V t
  let W₂ := ⋃ t ∈ T₂, V t
  have hW₁ : IsClosed W₁ :=
    (hfinT.subset fun t ht => ht.1).isClosed_biUnion fun t _ => hV t
  have hW₂ : IsClosed W₂ :=
    (hfinT.subset fun t ht => ht.1).isClosed_biUnion fun t _ => hV t
  -- Closed points give points valued in `K`.
  have closedPoint : ∀ y : ↥(pullback q s), IsClosed {y} →
      ∃ (yK : Spec (CommRingCat.of K) ⟶ pullback q s) (_ : yK ≫ pY = 𝟙 _)
        (u : Over.mk s ⟶ A.X) (_ : u.left = yK ≫ X), yK default = y := by
    intro y hy
    refine ⟨pointOfClosedPoint pY y hy, pointOfClosedPoint_comp pY y hy,
      Over.homMk (pointOfClosedPoint pY y hy ≫ X) ?_, rfl, pointOfClosedPoint_apply _ _ _ _⟩
    change (pointOfClosedPoint pY y hy ≫ X) ≫ A.X.hom = s
    rw [Category.assoc, hXA, ← Category.assoc, pointOfClosedPoint_comp, Category.id_comp]
  have hcover : W₁ ∪ W₂ = Set.univ := by
    by_contra hne
    have hne' : (W₁ ∪ W₂)ᶜ.Nonempty := by
      rw [Set.nonempty_compl]
      exact hne
    obtain ⟨y, hyU, hyc⟩ := nonempty_inter_closedPoints hne'
      (hW₁.union hW₂).isOpen_compl.isLocallyClosed
    obtain ⟨yK, hyK, u, hu, rfl⟩ := closedPoint y hyc
    obtain ⟨t, htn, htH⟩ := cover yK hyK u hu
    have hyV : yK default ∈ V t := (key yK hyK u hu t).mpr htH
    apply hyU
    by_cases ht : t ∈ Hs
    · exact Or.inl (Set.mem_biUnion (x := t) ⟨htn, ht⟩ hyV)
    · exact Or.inr (Set.mem_biUnion (x := t) ⟨htn, ht⟩ hyV)
  have hdisj : W₁ ∩ W₂ = ∅ := by
    by_contra hne
    have hne' : (W₁ ∩ W₂).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨y, ⟨hy₁, hy₂⟩, hyc⟩ := nonempty_inter_closedPoints hne'
      (hW₁.inter hW₂).isLocallyClosed
    obtain ⟨yK, hyK, u, hu, rfl⟩ := closedPoint y hyc
    obtain ⟨t₁, ⟨-, ht₁H⟩, hy₁⟩ := Set.mem_iUnion₂.mp hy₁
    obtain ⟨t₂, ⟨-, ht₂H⟩, hy₂⟩ := Set.mem_iUnion₂.mp hy₂
    have h₁ := (key yK hyK u hu t₁).mp hy₁
    have h₂ := (key yK hyK u hu t₂).mp hy₂
    apply ht₂H
    have : t₂ = (u / x₀ / t₁ * t₁) / (u / x₀ / t₂) := by
      rw [div_mul_cancel, div_div_self']
    rw [this]
    exact Hs.div_mem (Hs.mul_mem h₁ ht₁H) h₂
  -- Two explicit points of the geometric preimage.
  have special : ∀ v : Over.mk s ⟶ A.X, v ^ n = a₀ →
      ∃ (yK : Spec (CommRingCat.of K) ⟶ pullback q s) (_ : yK ≫ pY = 𝟙 _),
        v.left = yK ≫ X := by
    intro v hv
    have hv₁ : v.left ≫ g = P₀ ≫ i := by
      have := congrArg CommaMorphism.left ((hpowN _ v).trans hv)
      exact this
    have hv₂ : pullback.lift v.left P₀ hv₁ ≫ q = 𝟙 _ ≫ s := by
      simp [q, hP₀]
    refine ⟨pullback.lift (pullback.lift v.left P₀ hv₁) (𝟙 _) hv₂, by simp [pY], ?_⟩
    simp [X]
  obtain ⟨yK₀, hyK₀, hu₀⟩ := special x₀ hx₀
  obtain ⟨yK₁, hyK₁, hu₁⟩ := special (x₀ * t') (by rw [mul_pow, hx₀, ht', mul_one])
  have hy₀ : yK₀ default ∈ W₁ := by
    refine Set.mem_biUnion (x := 1) ⟨one_pow n, Hs.one_mem⟩ ?_
    rw [key yK₀ hyK₀ x₀ hu₀ 1, div_self', div_one]
    exact Hs.one_mem
  have hy₁ : yK₁ default ∈ W₂ := by
    refine Set.mem_biUnion (x := t') ⟨ht', ht'H⟩ ?_
    rw [key yK₁ hyK₁ (x₀ * t') hu₁ t', mul_div_cancel_left, div_self']
    exact Hs.one_mem
  -- Connectedness of the geometric preimage gives a contradiction.
  have hW₁open : IsOpen W₁ := by
    have : W₁ = W₂ᶜ := by
      ext y
      constructor
      · intro hy hy'
        have : y ∈ W₁ ∩ W₂ := ⟨hy, hy'⟩
        rw [hdisj] at this
        exact this
      · intro hy
        have : y ∈ W₁ ∪ W₂ := by rw [hcover]; trivial
        exact this.resolve_right hy
    rw [this]
    exact hW₂.isOpen_compl
  have huniv : W₁ = Set.univ := (IsClopen.eq_univ ⟨hW₁, hW₁open⟩ ⟨_, hy₀⟩)
  have : yK₁ default ∈ W₁ ∩ W₂ := ⟨huniv ▸ trivial, hy₁⟩
  rw [hdisj] at this
  exact this

end Langlands.AbelianScheme
