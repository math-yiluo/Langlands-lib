import StacksFrontier.Topology.Sober.Generization
import WeilConjectures.AlgebraicGeometry.Divisor.Image
import Langlands.Ngo.Hitchin.NormalizationMultidegree
import WeilConjectures.AlgebraicGeometry.Curve.DivisorIdealSheaf
import WeilConjectures.AlgebraicGeometry.Hilbert.Curve
import WeilConjectures.AlgebraicGeometry.NoetherianQuasicoherentSubmodules
import WeilConjectures.AlgebraicGeometry.FinitePushforwardCoherent
import WeilConjectures.AlgebraicGeometry.Modules.HilbertPolynomial
import WeilConjectures.AlgebraicGeometry.Curve.ExistsAmpleOfDimLEOne
import WeilConjectures.AlgebraicGeometry.AmpleImmersionAffineBase

/-! # Generation of the Picard group by point ideals -/

noncomputable section
universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry.Picard
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.Ngo.Hitchin.Multidegree

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {X : Scheme.{u}}
local notation "Pic" => Langlands.AlgebraicGeometry.Picard.Group

/-- The additive Picard class of an invertible module. -/
def moduleClass (M : X.Modules) [M.IsInvertible] : Pic X :=
  classOf X ⟨M, Mᵛ, Scheme.Modules.nonempty_tensorObj_dual_iso_unit M⟩

lemma moduleClass_congr {M N : X.Modules} [M.IsInvertible] [N.IsInvertible] (e : M ≅ N) :
    moduleClass M = moduleClass N := (classOf_eq_iff X _ _).mpr ⟨e⟩

lemma moduleClass_tensor (M N : X.Modules) [M.IsInvertible] [N.IsInvertible] :
    moduleClass (M ⊗ N) = moduleClass M + moduleClass N := by
  unfold moduleClass
  rw [← classOf_tensor]
  rfl

@[simp] lemma moduleClass_unit : moduleClass (𝟙_ X.Modules) = 0 := classOf_trivial X

lemma moduleClass_dual (M : X.Modules) [M.IsInvertible] : moduleClass Mᵛ = -moduleClass M := by
  refine eq_neg_of_add_eq_zero_right (α := Pic X) ?_
  rw [← moduleClass_tensor, moduleClass_congr (Scheme.Modules.nonempty_tensorObj_dual_iso_unit M).some,
    moduleClass_unit]

/-- The class of the ideal, with the sign of the negative of the divisor. -/
def idealClass {I : X.IdealSheafData} (hI : I.IsInvertible) : Pic X :=
  letI := hI.isInvertible_toModules
  moduleClass I.toModules

lemma idealClass_mul {I J : X.IdealSheafData} (hI : I.IsInvertible) (hJ : J.IsInvertible) :
    idealClass (hI.mul hJ) = idealClass hI + idealClass hJ := by
  have := hI.isInvertible_toModules
  have := hJ.isInvertible_toModules
  have := (hI.mul hJ).isInvertible_toModules
  have h := moduleClass_congr (hI.nonempty_toModules_iso_dual_tensorObj_mul hJ).some
  rw [moduleClass_tensor, moduleClass_dual] at h
  unfold idealClass
  exact (show ∀ a b c : Pic X, a = -b + c → c = a + b from by
    intro a b c e; rw [e]; abel) _ _ _ h

lemma idealClass_congr {I J : X.IdealSheafData} (hI : I.IsInvertible) (hJ : J.IsInvertible)
    (he : I = J) : idealClass hI = idealClass hJ := by subst J; rfl

lemma idealClass_top : idealClass (Scheme.IdealSheafData.isInvertible_top (X := X)) = 0 := by
  have h := Scheme.IdealSheafData.isInvertible_top (X := X)
  have he : idealClass (h.mul h) = idealClass h := by
    exact idealClass_congr _ _ (Scheme.IdealSheafData.mul_top _)
  exact (show ∀ a : Pic X, a + a = a → a = 0 from fun a e =>
    add_left_cancel (e.trans (add_zero _).symm)) _ ((idealClass_mul h h).symm.trans he)

lemma idealClass_pullback {I : X.IdealSheafData} (hI : I.IsInvertible) {Z : Scheme.{u}}
    (g : Z ⟶ X) (hg : (I.comap g).IsInvertible) :
    Group.pullback g (idealClass hI) = idealClass hg := by
  unfold idealClass moduleClass
  rw [Group.pullback_classOf]
  exact (classOf_eq_iff _ _ _).mpr (hI.nonempty_pullback_toModules_iso g hg)

open Scheme.IdealSheafData in
/-- Every effective Cartier divisor supported in `U` gives a class in any subgroup
containing the ideals of all closed points there, provided these are Cartier. -/
theorem idealClass_mem [IsNoetherian X] [JacobsonSpace X] (U : Set X) (H : AddSubgroup (Pic X))
    (hH : ∀ x ∈ U, ∀ hx : IsClosed {x}, ∃ h : (vanishingIdeal (X := X) ⟨{x}, hx⟩).IsInvertible,
      idealClass h ∈ H) {D : X.IdealSheafData} (hD : D.IsInvertible)
    (hU : (D.support : Set X) ⊆ U) : idealClass hD ∈ H := by
  classical
  by_contra hn
  let S : Set X.IdealSheafData := {I | (I.support : Set X) ⊆ U ∧ ∃ h : I.IsInvertible,
    idealClass h ∉ H}
  have hm := (noetherian_quasicoherent_submodules X _
    (Scheme.Modules.isCoherent_unit_of_finite_to_locallyNoetherian (𝟙 X))).2.2
  obtain ⟨I, ⟨hi, hI, hiH⟩, hmax⟩ := hm S ⟨D, hU, hD, hn⟩
  have hne : (I.support : Set X).Nonempty := by
    by_contra hem
    have hbot : I.support = ⊥ := SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp hem)
    have he := (I.support_eq_bot_iff.mp hbot)
    subst I
    exact hiH (idealClass_top.symm ▸ H.zero_mem)
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hne I.support.isClosed.isLocallyClosed
  let P := vanishingIdeal (X := X) ⟨{x}, hxc⟩
  obtain ⟨hP, hpH⟩ := hH x (hi hx) hxc
  have hle : I ≤ P := le_support_iff_le_vanishingIdeal.mp (Set.singleton_subset_iff.mpr hx)
  let J := I.colon P hP.fg_ideal
  have hJ : J.IsInvertible := isInvertible_colon hI hP hle
  have he : I = J * P := eq_colon_mul hI hP hle
  have hIJ : I ≤ J := he.le.trans (J.mul_le_left' P)
  have hnot : J ≠ I := by
    intro eq
    have he' : P * J = ⊤ * J := by rw [mul_comm P, ← he, top_mul, eq]
    have ht : P = ⊤ := hJ.mul_right_cancel he'
    have hxP : x ∈ P.support := by
      change x ∈ (P.support : Set X)
      unfold P
      rw [coe_support_vanishingIdeal]
      exact rfl
    rw [ht] at hxP
    exact hxP
  have hjH : idealClass hJ ∈ H := by
    by_contra hn'
    exact hnot (hmax J ⟨Set.Subset.trans (support_antitone hIJ) hi, hJ, hn'⟩ hIJ)
  apply hiH
  have ha := H.add_mem hjH hpH
  rw [← idealClass_mul] at ha
  rw [idealClass_congr hI (hJ.mul hP) he]
  exact ha

variable {k : Type u} [Field k]

open Scheme.Modules in
private lemma separate (J : X.IdealSheafData) (N : X.Modules) [N.IsInvertible]
    (σ : SheafOfModules.GeneratingSections (J.toModules ⊗ₘ N))
    (x : X) (hx : x ∈ J.support.compl) :
    ∃ t : 𝟙_ X.Modules ⟶ N, x ∈ (Hom.zeroLocus t).support.compl ∧
      ∀ y ∈ J.support, y ∉ (Hom.zeroLocus t).support.compl := by
  have := IsInvertible.sheafOfModules_isInvertible N
  let U : X.Opens := J.support.compl
  let F := restrictFunctor U.ι
  let g := J.toModulesι ▷ N ≫ (λ_ N).hom
  have he : Epi (F.map (σ.π ≫ g)) := by
    have : IsIso ((restrictFunctor U.ι).map J.toModulesι) :=
      J.isIso_restrictFunctor_map_toModulesι (U := U) (fun _ h => h)
    have := isIso_restrictFunctor_map_whiskerRight J.toModulesι N (U := U)
    have : Epi σ.π := σ.epi
    have hπ : Epi ((restrictFunctor U.ι).map σ.π) := Functor.map_epi _ _
    dsimp only [F, g]
    rw [Functor.map_comp, Functor.map_comp]
    exact epi_comp' hπ (epi_comp' inferInstance inferInstance)
  obtain ⟨i, hi⟩ := exists_generatesAt_of_epi (σ.π ≫ g) (U := U) (x := x) hx he
  let a := SheafOfModules.ιFree (R := X.ringCatSheaf) i
  refine ⟨a ≫ σ.π ≫ g, (generatesAt_iff_mem_compl_support _ _).mp hi, fun y hy h => ?_⟩
  apply not_generatesAt_of_factors J (a ≫ σ.π) (y := y) hy
  apply (generatesAt_iff_mem_compl_support _ _).mpr
  simpa only [g, Category.assoc] using h

open Scheme.Modules in
/-- Twist an arbitrary invertible module so its section generates at a prescribed
finite set of closed points. This is the version with a fixed extra tensor factor
of `exists_forall_mem_compl_support_zeroLocus`. -/
lemma avoid_closed [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) {A : X.Modules}
    (ha : AlgebraicGeometry.IsAmple f A) (M : X.Modules) [M.IsInvertible]
    (S : Finset X) (hc : (S : Set X) ⊆ closedPoints X) :
    ∃ b : ℕ, ∀ n ≥ b, ∃ s : 𝟙_ X.Modules ⟶ M ⊗ A.tensorPow n,
      ∀ x ∈ S, x ∈ (Hom.zeroLocus s).support.compl := by
  classical
  have := ha.isInvertible
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => ⟨0, by simp⟩⟩
  | insert x S hx ih =>
    have hS : (S : Set X) ⊆ closedPoints X := fun _ h => hc (Finset.mem_insert_of_mem h)
    obtain ⟨a, h₁⟩ := ih hS
    let T : Closeds X := ⟨S, by
      rw [← Set.biUnion_of_singleton (S : Set X)]
      exact S.finite_toSet.isClosed_biUnion fun y hy => hS hy⟩
    let J := Scheme.IdealSheafData.vanishingIdeal T
    have hsupp : (J.support : Set X) = S := Scheme.IdealSheafData.coe_support_vanishingIdeal T
    have := isQuasicoherent_toModules J
    have := isFinitePresentation_toModules J
    have := isQuasicoherent_tensorObj J.toModules M
    have := isFinitePresentation_tensorObj J.toModules M
    obtain ⟨b, h₂⟩ := exists_generatingSections_tensorObj_tensorPow f ha (J.toModules ⊗ M)
    refine ⟨max a b, fun n hn => ?_⟩
    obtain ⟨s, hs⟩ := h₁ n (le_of_max_le_left hn)
    have := IsInvertible.sheafOfModules_isInvertible (M ⊗ A.tensorPow n)
    by_cases h : x ∈ (Hom.zeroLocus s).support.compl
    · exact ⟨s, (Finset.forall_mem_insert _ _ _).mpr ⟨h, hs⟩⟩
    obtain ⟨σ⟩ := h₂ n (le_of_max_le_right hn)
    let e := α_ J.toModules M (A.tensorPow n)
    obtain ⟨t, ht, ht'⟩ := separate J (M ⊗ A.tensorPow n)
      (SheafOfModules.GeneratingSections.equivOfIso e σ) x (by
        change x ∉ (J.support : Set X); rw [hsupp]; exact hx)
    refine ⟨s + t, (Finset.forall_mem_insert _ _ _).mpr ⟨?_, fun y hy => ?_⟩⟩
    · rw [add_comm]; exact mem_compl_support_zeroLocus_add ht h
    · apply mem_compl_support_zeroLocus_add (hs y hy)
      exact ht' y (show y ∈ (J.support : Set X) from hsupp.symm ▸ hy)

private lemma cartier [IsReduced X] (I : X.IdealSheafData) (hI : I.IsLocallyPrincipal)
    (h : ∀ x ∈ genericPoints X, x ∉ (I.support : Set X)) : I.IsInvertible := by
  intro x
  obtain ⟨V, hx, a, ha⟩ := hI x
  refine ⟨V, hx, a, mem_nonZeroDivisors_iff_left.mpr fun b hb => ?_, ha⟩
  rw [← Ideal.mem_bot, ← Ideal.radical_bot_of_isReduced, ← Ideal.sInf_minimalPrimes]
  refine Ideal.mem_sInf.mpr fun P hP => (hP.1.1.mem_or_mem
    (show a * b ∈ P from hb ▸ P.zero_mem)).resolve_left fun hap => ?_
  let p : Spec Γ(X, V.1) := ⟨P, hP.1.1⟩
  have hp : p ∈ genericPoints (Spec Γ(X, V.1)) := PrimeSpectrum.mem_genericPoints_iff.mpr hP
  have hg : V.2.fromSpec p ∈ genericPoints X := by
    rw [mem_genericPoints_iff_forall_specializes_eq] at hp ⊢
    intro y hy
    obtain ⟨q, rfl⟩ : y ∈ Set.range V.2.fromSpec :=
      V.2.fromSpec.isOpenEmbedding.isOpen_range.stableUnderGeneralization hy ⟨p, rfl⟩
    rw [hp q (V.2.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp hy)]
  exact h _ hg ((I.fromSpec_mem_support_iff V p).mpr
    (ha.trans_le ((Ideal.span_singleton_le_iff_mem P).mpr hap)))

private lemma ample (f : X ⟶ Spec (.of k)) [IsProper f] (hd : topologicalKrullDim X ≤ 1) :
    ∃ A : X.Modules, AlgebraicGeometry.IsAmple f A := by
  obtain ⟨L, hL, ha⟩ := Scheme.Modules.exists_isAmple_of_dim_le_one f hd
  obtain ⟨_, _, d, i, hi, hif, _⟩ := ha.exists_immersion_affine_base k X f L
  let a := ℙ(ULift.{u} (Fin (d + 1)); Spec (.of k)) ↘ Spec (.of k)
  have : IsProper (i ≫ a) := hif.symm ▸ inferInstanceAs (IsProper f)
  have : IsProper i := IsProper.of_comp i a
  have hc : IsClosedImmersion i := IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range
  have hv : IsVeryAmple f (ProjectiveSpace.twistRestrict i 1) :=
    ⟨_, i, inferInstance, hc, hif, ⟨Iso.refl _⟩⟩
  exact ⟨_, hv.isInvertible, 1, Nat.one_pos, hv.tensorPow Nat.one_pos⟩

open Scheme.IdealSheafData in
/-- A subgroup containing all closed point ideals on a cofinite Cartier locus
contains every Picard class on a reduced proper scheme of dimension at most one. -/
theorem generated [IsReduced X] (f : X ⟶ Spec (.of k)) [IsProper f]
    (hd : topologicalKrullDim X ≤ 1) (U : Set X) (hu : Uᶜ.Finite) (H : AddSubgroup (Pic X))
    (hH : ∀ x ∈ U, ∀ hx : IsClosed {x}, ∃ h : (vanishingIdeal (X := X) ⟨{x}, hx⟩).IsInvertible,
      idealClass h ∈ H) (a : Pic X) : a ∈ H := by
  classical
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨A, ha⟩ := ample f hd
  have := ha.isInvertible
  let E := Uᶜ ∪ genericPoints X
  have hE : E.Finite := hu.union (genericPoints.finite NoetherianSpace.finite_irreducibleComponents)
  have hspec (x : E) : ∃ y : X, x.val ⤳ y ∧ IsClosed {y} := by
    obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints
      ((Set.singleton_nonempty x.val).mono subset_closure) isClosed_closure.isLocallyClosed
    exact ⟨y, specializes_iff_mem_closure.mpr hy, hc⟩
  choose y hy hc using hspec
  have := hE.to_subtype
  let S := (Set.finite_range y).toFinset
  have hS : (S : Set X) ⊆ closedPoints X := by
    simp only [S, Set.Finite.coe_toFinset]
    exact Set.range_subset_iff.mpr hc
  have good (M : X.Modules) [M.IsInvertible] :
      ∃ b : ℕ, ∀ n ≥ b, moduleClass (M ⊗ A.tensorPow n) ∈ H := by
    obtain ⟨b, hb⟩ := avoid_closed f ha M S hS
    refine ⟨b, fun n hn => ?_⟩
    obtain ⟨s, hs⟩ := hb n hn
    have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (M ⊗ A.tensorPow n)
    have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (𝟙_ X.Modules)
    let I := Scheme.Modules.Hom.zeroLocus s
    have he (x : X) (hx : x ∈ E) : x ∉ (I.support : Set X) :=
      I.support.compl.isOpen.stableUnderGeneralization (hy ⟨x, hx⟩)
        (hs _ ((Set.finite_range y).mem_toFinset.mpr ⟨⟨x, hx⟩, rfl⟩))
    have hI := cartier I (Scheme.Modules.Hom.isLocallyPrincipal_zeroLocus s)
      (fun x hx => he x (.inr hx))
    have hi := idealClass_mem U H hH hI (fun x hx => by
      by_contra h; exact he x (.inl h) hx)
    have := hI.isInvertible_toModules
    obtain ⟨e⟩ := Scheme.Modules.Hom.nonempty_iso_dual_toModules_tensorObj s hI
    rw [moduleClass_congr (e ≪≫ ρ_ I.toModulesᵛ), moduleClass_dual]
    exact H.neg_mem hi
  let L := Group.lineBundleRepresentative X a
  have := Curve.invertible (Over.mk f) L
  obtain ⟨b, hb⟩ := good L.obj
  obtain ⟨c, hc'⟩ := good (𝟙_ X.Modules)
  have h := H.sub_mem (hb (max b c) (le_max_left _ _)) (hc' (max b c) (le_max_right _ _))
  rw [moduleClass_tensor, moduleClass_tensor, moduleClass_unit, zero_add, add_sub_cancel_right] at h
  have hL : moduleClass L.obj = a := Group.classOf_lineBundleRepresentative X a
  exact hL ▸ h

end Langlands.Ngo.Hitchin.Multidegree
