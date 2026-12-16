import Langlands.Ngo.Counting.FixedMass
import Langlands.CategoryTheory.GroupoidPresentationProof
import Langlands.Endoscopy.ActionOrbitalProof

/-! # Weighted cardinality of a single Frobenius conjugacy class -/

namespace Langlands.Ngo.Counting

open CategoryTheory MeasureTheory MulAction
open GroupoidCardinality Endoscopy.ActionOrbital QuotientIntegration

universe u v w t

variable {P : Type u} [Group P] {M : Type v} [MulAction P M]
  {σ : P ≃* P} {τ : M ≃ M} {he : ∀ h m, τ (h • m) = σ h • τ m} {p : P}
  {G : Type w} [Group G] {X : Type t} [MulAction G X] {x : X}
  {U : Set X} {K : Subgroup G} {S : Finset G}

private def atTwist (he : ∀ h m, τ (h • m) = σ h • τ m) (m : FixedTwist p τ) :
    (twistClass σ τ he p).FullSubcategory :=
  ⟨ActionCategory.objEquiv P _ (⟨m.val, p, m.property⟩ : TwistedPoint σ τ he),
    1, show 1 * p * (σ 1)⁻¹ = p by simp⟩

private theorem classGroupoid :
    IsGroupoid (twistClass σ τ he p).FullSubcategory := by
  constructor
  intro x y f
  exact (ObjectProperty.isIso_hom_iff f).mp (by infer_instance)

private theorem reduceTwist (z : (twistClass σ τ he p).FullSubcategory) :
    ∃ m : FixedTwist p τ, Nonempty (z ⟶ atTwist he m) := by
  obtain ⟨h, hh⟩ := z.property
  let y := h • z.obj.back
  have hy : y.twist = p := hh
  have hf : p • τ y.point = y.point := hy ▸ y.fixed
  refine ⟨⟨y.point, hf⟩, ⟨⟨⟨h, ?_⟩⟩⟩⟩
  change y = (⟨y.point, p, hf⟩ : TwistedPoint σ τ he)
  exact TwistedPoint.ext rfl hy

variable {ρ : stabilizer G x →* P}
  {e : FixedTwist p τ ≃ ↥(TwistedCoset.locus K x U)}

private theorem mkArrow (he : ∀ h m, τ (h • m) = σ h • τ m)
    (hr : ∀ h : P, h ∈ ρ.range ↔ h * p * (σ h)⁻¹ = p)
    (heq : ∀ (a : stabilizer G x) (m n : FixedTwist p τ), ρ a • m.val = n.val ↔
      a.val • (e m).val = (e n).val)
    (a : stabilizer G x) (m n : FixedTwist p τ) (ha : a.val • (e m).val = (e n).val) :
    ∃ f : atTwist he m ⟶ atTwist he n, f.hom.hom = ρ a := by
  have h : (ρ a) • (atTwist he m).obj.back = (atTwist he n).obj.back :=
    TwistedPoint.ext ((heq a m n).mpr ha) ((hr _).mp ⟨a, rfl⟩)
  exact ⟨⟨⟨ρ a, h⟩⟩, rfl⟩

private theorem liftArrow
    (hr : ∀ h : P, h ∈ ρ.range ↔ h * p * (σ h)⁻¹ = p)
    (heq : ∀ (a : stabilizer G x) (m n : FixedTwist p τ), ρ a • m.val = n.val ↔
      a.val • (e m).val = (e n).val)
    {m n : FixedTwist p τ} (f : atTwist he m ⟶ atTwist he n) :
    ∃ a : stabilizer G x, ρ a = f.hom.hom ∧ a.val • (e m).val = (e n).val := by
  have h : (f.hom.hom : P) • (atTwist he m).obj.back = (atTwist he n).obj.back :=
    f.hom.map_val
  obtain ⟨a, ha⟩ := (hr _).mpr (congrArg TwistedPoint.twist h)
  refine ⟨a, ha, (heq _ _ _).mp ?_⟩
  rw [ha]
  exact congrArg TwistedPoint.point h

private theorem coset_iff {H : Subgroup G} (a : H) (s : G) :
    a ∈ cosetStabilizer G H K s ↔ a.val • (QuotientGroup.mk s : G ⧸ K) =
      QuotientGroup.mk s := by
  change s⁻¹ * a.val * (s⁻¹)⁻¹ ∈ K ↔
    (QuotientGroup.mk (a.val * s) : G ⧸ K) = QuotientGroup.mk s
  rw [eq_comm (a := (QuotientGroup.mk (a.val * s) : G ⧸ K)), QuotientGroup.eq, inv_inv,
    mul_assoc]

/-- The kernel acts trivially on the coset. The arrow labels identify the
automorphisms with the image of the coset stabilizer under `ρ`. -/
private theorem autoCard
    (he : ∀ h m, τ (h • m) = σ h • τ m)
    (hr : ∀ h : P, h ∈ ρ.range ↔ h * p * (σ h)⁻¹ = p)
    (heq : ∀ (a : stabilizer G x) (m n : FixedTwist p τ), ρ a • m.val = n.val ↔
      a.val • (e m).val = (e n).val)
    (m : FixedTwist p τ) (s : G) (hs : (e m).val = QuotientGroup.mk s) :
    ρ.ker ≤ cosetStabilizer G (stabilizer G x) K s ∧
      Nat.card (atTwist he m ⟶ atTwist he m) =
        ρ.ker.relIndex (cosetStabilizer G (stabilizer G x) K s) := by
  constructor
  · intro a ha
    rw [coset_iff, ← hs, ← heq, MonoidHom.mem_ker.mp ha, one_smul]
  rw [Subgroup.relIndex_ker]
  let B := cosetStabilizer G (stabilizer G x) K s
  have hmem (f : atTwist he m ⟶ atTwist he m) : (f.hom.hom : P) ∈ B.map ρ := by
    obtain ⟨a, ha, hm⟩ := liftArrow hr heq f
    refine ⟨a, ?_, ha⟩
    rw [hs] at hm
    exact (coset_iff a s).mpr hm
  let F : (atTwist he m ⟶ atTwist he m) → B.map ρ := fun f => ⟨f.hom.hom, hmem f⟩
  apply Nat.card_congr (Equiv.ofBijective F _)
  constructor
  · intro f g h
    exact ObjectProperty.hom_ext _ (Functor.Elements.hom_ext (congrArg Subtype.val h))
  · rintro ⟨_, a, ha, rfl⟩
    have h := (coset_iff a s).mp ha
    rw [← hs] at h
    obtain ⟨f, hf⟩ := mkArrow he hr heq a m m h
    exact ⟨f, Subtype.ext hf⟩

/-- When only the source index is reachable, all arrows to the family are loops. -/
private theorem uniqueTarget {C : Type*} [Category C] {I : Type*} (r : I → C) (i : I)
    (h : ∀ j, (r i ⟶ r j) → i = j) :
    Nat.card (ArrowsTo r (r i)) = Nat.card (r i ⟶ r i) := by
  symm
  apply Nat.card_congr (Equiv.ofBijective (fun f => (⟨i, f⟩ : ArrowsTo r (r i))) _)
  constructor
  · intro f g heq
    exact eq_of_heq (Sigma.mk.inj heq).2
  · rintro ⟨j, f⟩
    obtain rfl := h j f
    exact ⟨f, rfl⟩

private theorem represent (hS : IsUnitTransversal G x K U S)
    (e : FixedTwist p τ ≃ ↥(TwistedCoset.locus K x U)) :
    ∃ m : S → FixedTwist p τ, ∀ s, (e (m s)).val = QuotientGroup.mk s.val := by
  have hmem (s : S) : (QuotientGroup.mk s.val : G ⧸ K) ∈ TwistedCoset.locus K x U :=
    ⟨s.val, rfl, (hS.2 _).mpr ⟨s.val, s.property, mem_cosetImage_self _ _ _⟩⟩
  refine ⟨fun s => e.symm ⟨_, hmem s⟩, fun s => ?_⟩
  rw [e.apply_symm_apply]

private theorem coverClass
    (hr : ∀ h : P, h ∈ ρ.range ↔ h * p * (σ h)⁻¹ = p)
    (heq : ∀ (a : stabilizer G x) (m n : FixedTwist p τ), ρ a • m.val = n.val ↔
      a.val • (e m).val = (e n).val)
    (hS : IsUnitTransversal G x K U S)
    (m : S → FixedTwist p τ) (hm : ∀ s, (e (m s)).val = QuotientGroup.mk s.val)
    (z : (twistClass σ τ he p).FullSubcategory) :
    ∃ s : S, Nonempty (z ≅ atTwist he (m s)) := by
  let _ : IsGroupoid (twistClass σ τ he p).FullSubcategory := classGroupoid
  obtain ⟨n, ⟨f⟩⟩ := reduceTwist z
  obtain ⟨g, hg, hU⟩ := (e n).property
  obtain ⟨s, hs, hsg⟩ := (hS.2 g).mp hU
  obtain ⟨a, ha⟩ := (mem_cosetImage_iff _ _ _).mp hsg
  have h : a.val • (e n).val = (e (m ⟨s, hs⟩)).val := by
    rw [← hg, hm]
    exact ((QuotientGroup.eq).mpr ha).symm
  obtain ⟨f', _⟩ := mkArrow he hr heq a n (m ⟨s, hs⟩) h
  exact ⟨⟨s, hs⟩, ⟨asIso (f ≫ f')⟩⟩

private theorem arrowsCard
    (he : ∀ h m, τ (h • m) = σ h • τ m)
    (hr : ∀ h : P, h ∈ ρ.range ↔ h * p * (σ h)⁻¹ = p)
    (heq : ∀ (a : stabilizer G x) (m n : FixedTwist p τ), ρ a • m.val = n.val ↔
      a.val • (e m).val = (e n).val)
    (hS : IsUnitTransversal G x K U S)
    (m : S → FixedTwist p τ) (hm : ∀ s, (e (m s)).val = QuotientGroup.mk s.val)
    (s : S) :
    Nat.card (ArrowsTo (fun i => atTwist he (m i)) (atTwist he (m s))) =
      ρ.ker.relIndex (cosetStabilizer G (stabilizer G x) K s.val) := by
  refine (uniqueTarget (fun i => atTwist he (m i)) s ?_).trans
    (autoCard he hr heq (m s) s.val (hm s)).2
  intro j f
  obtain ⟨a, _, ha⟩ := liftArrow hr heq f
  rw [hm, hm] at ha
  by_contra hne
  have hd := hS.1 s.property j.property (fun h => hne (Subtype.ext h))
  exact Set.disjoint_left.mp hd (mem_cosetImage_self _ _ _)
    ((mem_cosetImage_iff _ _ _).mpr ⟨a, QuotientGroup.eq.mp ha.symm⟩)

/-- The mass of one twist class is the character value times the kernel volume
and the unit orbital integral. -/
theorem fixedMass : FixedMassStatement.{u,v,w,t} := by
  classical
  intro P _ M _ σ τ he p G _ _ _ _ _ _ X _ x H hH _ _ _ _ dg _ dt _ _ ν hν
    K hKo hKc hK U S hS ρ hLo hLc hr e heq
  let _ : IsGroupoid (twistClass σ τ he p).FullSubcategory := classGroupoid
  obtain ⟨m, hm⟩ := represent hS e
  let r := fun s => atTwist he (m s)
  have hle : ∀ g ∈ S, ρ.ker ≤ cosetStabilizer G H K g :=
    fun g hg => (autoCard he hr heq _ g (hm ⟨g, hg⟩)).1
  obtain ⟨hpos, hmass⟩ := (unitMass G X x hH dg dt ν hν K hKo hKc hK U S hS).2.2
    ρ.ker hLo hLc hle
  have hcard (s : S) : Nat.card (ArrowsTo r (r s)) =
      ρ.ker.relIndex (cosetStabilizer G H K s.val) := arrowsCard he hr heq hS m hm s
  have hfin (s : S) : Finite (ArrowsTo r (r s)) :=
    Nat.finite_of_card_ne_zero ((hcard s).trans_ne (hpos s.val s.property).ne')
  obtain ⟨hf, heval⟩ :=
    presentation.{u, max u v, w, 0, 0}.1 _ S r (coverClass hr heq hS m hm) hfin
  refine ⟨hf, fun χ hχ => ?_⟩
  rw [heval, hmass, Finset.sum_subtype S (p := fun g => g ∈ S) (fun _ => Iff.rfl),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hcard, div_eq_mul_inv]
  rfl

end Langlands.Ngo.Counting
