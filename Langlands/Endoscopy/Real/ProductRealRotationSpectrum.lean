import Langlands.Endoscopy.Real.ProductRealRotationWeyl

/-! # The real plane signs of oriented spectral classes -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}

/-- Read the signs of the real planes in order of the placed chamber weights. -/
def placementSigns (hn : s.NO = 2 * (m + 1)) (z : PairSigns m) (b : Move s) : RotationSigns z :=
  ⟨planeSigns hn b z,Fintype.card_congr ((planeOrder hn b).subtypeEquiv fun _ => Iff.rfl)⟩

theorem placementSigns_surjective (hn : s.NO = 2 * (m + 1)) (z : PairSigns m) (a : Move s) :
    Function.Surjective fun b : ParityMoves a => placementSigns hn z b.val := by
  intro r
  obtain ⟨p,hp⟩ := exists_planeOrder hn r.property
  exact ⟨⟨(p,a.2),rfl⟩,Subtype.ext hp⟩

theorem planeSigns_moveSubstitution (hn : s.NO = 2 * (m + 1)) (p b : Move s) (z : PairSigns m) :
    planeSigns hn (moveSubstitution p b) z = planeSigns hn b (planeSigns hn p z) := by
  funext i
  simp [planeSigns,planeOrder,moveSubstitution]

private theorem substitution_exists (b c : Move s) : ∃ p : Move s, moveSubstitution p b = c := by
  refine ⟨(c.1 * b.1⁻¹,fun j => xor (b.2 (b.1.symm j)) (c.2 (b.1.symm j))),Prod.ext ?_ ?_⟩
  · exact inv_mul_cancel_right _ _
  · funext i
    change xor (b.2 i) (xor (b.2 (b.1.symm (b.1 i))) (c.2 (b.1.symm (b.1 i)))) = c.2 i
    rw [Equiv.symm_apply_apply]
    cases b.2 i <;> cases c.2 i <;> rfl

theorem placementSigns_eq_iff (b c : ParityMoves a) :
    placementSigns hn z b.val = placementSigns hn z c.val ↔
      ∃ p : Move s, PreservesPlanes hn z p ∧ moveSubstitution p b.val = c.val := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := substitution_exists b.val c.val
    refine ⟨p,⟨?_,?_⟩,hp⟩
    · have he : flips p * flips b.val = 1 * flips b.val := by
        rw [← flips_moveSubstitution,hp,one_mul,← b.property,← c.property]
      exact mul_right_cancel₀ (by rcases flips_sign b.val with h|h <;> simp [h]) he
    · have he : planeSigns hn b.val z = planeSigns hn c.val z := congrArg Subtype.val h
      rw [← hp,planeSigns_moveSubstitution] at he
      funext i
      obtain ⟨j,rfl⟩ := (planeOrder hn b.val).surjective i
      exact (congrFun he j).symm
  · rintro ⟨p,hp,he⟩
    apply Subtype.ext
    change planeSigns hn b.val z = planeSigns hn c.val z
    rw [← he,planeSigns_moveSubstitution,hp.2]

namespace Frame

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  {F : Frame R 𝔥 P s} (hind : LinearIndependent ℝ F.form)
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {k : s.I → ℕ} {C : Chamber s k} {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (ha : OrientedSpectrum φ (C.exponent a))
  {d : ℝˣ} {e : Chart d z} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)

local notation "W" => R.cartanWeylGroup 𝔥

/-- The class whose support contains the lifted weight of the placement. -/
def placementClass (b : ParityMoves a) : F.OrientedClasses.{u,v,w} μ φ :=
  (classPartition hc ht hP hind h hx (ha.moveEquiv h hx b)).1

theorem placementClass_surjective : Function.Surjective
    (placementClass.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha) := by
  intro X
  obtain ⟨y,hy⟩ := (classPartition hc ht hP hind h hx).surjective (X,1)
  obtain ⟨b,rfl⟩ := (ha.moveEquiv h hx).surjective y
  exact ⟨b,congrArg Prod.fst hy⟩

include M E in
theorem placementClass_eq_iff (b c : ParityMoves a) :
    placementClass.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha b =
      placementClass hc ht hP hind h hx ha c ↔ placementSigns hn z b.val = placementSigns hn z c.val := by
  rw [placementClass,placementClass,classPartition_eq_iff,placementSigns_eq_iff]
  constructor
  · rintro ⟨w',hw',_⟩
    obtain ⟨n,rfl⟩ := QuotientGroup.mk_surjective w'
    obtain ⟨p,hp,hv⟩ := M.exists_move hind E n
    have hreal : F.RealizesMove n p := hv
    refine ⟨p,hp,?_⟩
    let b' : ParityMoves a := ⟨moveSubstitution p b.val,by
      rw [flips_moveSubstitution,hp.1,one_mul,← b.property]⟩
    have he : F.weightLift (ha.moveEquiv h hx b').val = F.weightLift (ha.moveEquiv h hx c).val :=
      (hreal.weightLift hc ht hP hind C b.val).symm.trans hw'
    have he' : ha.moveEquiv h hx b' = ha.moveEquiv h hx c := by
      apply orientedFrequency_injective hc ht hP hind h hx
      exact ContinuousMonoidHom.ext fun y => DFunLike.congr_fun he y
    exact congrArg Subtype.val ((ha.moveEquiv h hx).injective he')
  · rintro ⟨p,hp,he⟩
    obtain ⟨n,hv⟩ := M.exists_normalizer hind E hp
    have hreal : F.RealizesMove n p := hv
    have hw := hreal.weightLift hc ht hP hind C b.val
    rw [he] at hw
    refine ⟨(n : W),hw,fun v hv => ?_⟩
    exact weightLift_free hc ht hP hind hx ((ha.moveEquiv h hx b).property.signed h hx)
      (hv.trans hw.symm)

/-- The sign assignment of an oriented class in chamber order. -/
def spectralSigns : F.OrientedClasses.{u,v,w} μ φ ≃ RotationSigns z := by
  let κ := placementClass.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha
  let pick := Function.surjInv (placementClass_surjective.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha)
  have hk (X) : κ (pick X) = X := Function.surjInv_eq _ X
  apply Equiv.ofBijective (fun X => placementSigns hn z (pick X).val)
  constructor
  · intro X Y hXY
    have he : κ (pick X) = κ (pick Y) :=
      (placementClass_eq_iff hc ht hP hind h hx ha M E _ _).mpr hXY
    rwa [hk,hk] at he
  · intro r
    obtain ⟨b,rfl⟩ := placementSigns_surjective hn z a r
    exact ⟨κ b,(placementClass_eq_iff hc ht hP hind h hx ha M E _ _).mp (hk (κ b))⟩

theorem spectralSigns_placementClass (b : ParityMoves a) :
    spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E
      (placementClass hc ht hP hind h hx ha b) = placementSigns hn z b.val :=
  (placementClass_eq_iff hc ht hP hind h hx ha M E _ b).mp
    (Function.surjInv_eq (placementClass_surjective.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha) _)

include M E hP hind h hx ha in
theorem card_orientedClasses_of_rotationModel (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    Nat.card (F.OrientedClasses.{u,v,w} μ φ) = Nat.choose (m + 1) (positivePlanes z) := by
  rw [Nat.card_congr (spectralSigns hc ht hP hind h hx ha M E),
    Nat.card_eq_fintype_card,card_rotationSigns]

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
