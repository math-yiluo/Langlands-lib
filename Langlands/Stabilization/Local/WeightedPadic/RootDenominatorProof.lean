import Langlands.Stabilization.Local.WeightedPadic.GalleryDenominator
import Langlands.Stabilization.Local.WeightedPadic.RootDenominator
import Langlands.Stabilization.Local.WeightedPadic.RankOneFractionProof
import Langlands.Stabilization.Local.WeightedPadic.StandardIntertwiningProof

/-! # Separating-root denominators by induction along galleries -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances ComplexTwist
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v r

namespace RationalChambers
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {C : RationalChambers L e R a}
  {P Q : ↥(parabolics R a)} {N : OpenSubgroup (rationalPoints X.G)}
  {τ : TemperedOmega.{u} M} {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  {i : H →ₗ[ℂ] sections (C.chart P) e τ 0}

private theorem same_chart {j : K →ₗ[ℂ] sections (C.chart P) e τ 0} (hj : Function.Injective j)
    {m : RadicalMeasure (C.chart P) (C.chart P)} {s t : ComplexTwist Λ} {U V : H →L[ℂ] K}
    (hs : StandardIntegral (C.chart P) (C.chart P) e τ m i j s U)
    (ht : StandardIntegral (C.chart P) (C.chart P) e τ m i j t V) : U = V := by
  ext x
  apply hj
  apply Subtype.ext
  funext y
  have hP : StandardIntegral.Factors (C.chart P) := C.A.factor P
  obtain ⟨b,u,k,rfl⟩ := hP y
  rw [(j (U x)).prop.2, (j (V x)).prop.2]
  obtain ⟨f,hf,h⟩ := hs x k
  obtain ⟨g,hg,h'⟩ := ht x k
  have he : f = g := by
    funext w
    obtain ⟨w',rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective w
    have hfac : w'.val * k.val = (C.chart P).L.chart.i 1 * w'.val * k.val := by simp
    rw [hf w' 1 w' k hfac, hg w' 1 w' k hfac, StandardChart.height_one M, map_zero,
      TwistPolynomial.val_zero, TwistPolynomial.val_zero]
  subst g
  rw [StandardIntegral.uniqueWeak h h']

private theorem diagonal {j : K →ₗ[ℂ] sections (C.chart P) e τ 0} (hj : Function.Injective j)
    {m : RadicalMeasure (C.chart P) (C.chart P)} {A : IntertwinerFraction Λ H K}
    (hA : A.Continues (C.chart P) (C.chart P) e τ m i j) :
    HasRootDenominator C.realize (P.val \ P.val) A := by
  obtain ⟨s,hs,hn⟩ := hA.1
  rw [sdiff_self]
  apply HasRootDenominator.of_constant (A.value (twistValues s)) (s := s)
  filter_upwards [isOpen_interior.mem_nhds hs,
    (ComplexTwist.continuous_laurent A.den).continuousAt.eventually_ne hn] with t ht hnt
  exact ⟨hnt,same_chart hj (hA.2 t ht hnt) (hA.2 s hs hn)⟩

variable [CharZero F] [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
  {j : K →ₗ[ℂ] sections (C.chart Q) e τ 0}

private theorem continuations (hl : FullLattice Λ) (hn : N.toSubgroup ≤ C.baseChart.L.chart.K)
    (hi : FixedBlock (C.chart P) e τ N i) (hj : FixedBlock (C.chart Q) e τ N j) :
    (∃ (m : RadicalMeasure (C.chart P) (C.chart Q)) (A : IntertwinerFraction Λ H K),
      A.Continues (C.chart P) (C.chart Q) e τ m i j) ∧
    ∀ (m : RadicalMeasure (C.chart P) (C.chart Q)) (A : IntertwinerFraction Λ H K),
      A.Continues (C.chart P) (C.chart Q) e τ m i j → IsOpen A.regular ∧ Dense A.regular := by
  have hL : CommonLevi (C.chart P) (C.chart Q) :=
    ⟨(C.inclusions P).trans (C.inclusions Q).symm, (C.origins P).trans (C.origins Q).symm,
      (C.A.sameCompact P).trans (C.A.sameCompact Q).symm⟩
  obtain ⟨⟨m⟩,hf,hst⟩ := standardIntertwining.{u,v,0,0,0} (C.chart P) (C.chart Q) e τ hL hl
  obtain ⟨_,_,hp,hq⟩ := hf N
  have hc (T : ↥(parabolics R a)) : N.toSubgroup ≤ (C.chart T).L.chart.K := by
    change _ ≤ (C.A.parabolic T).chart.K
    rw [C.A.sameCompact T]
    exact hn
  have st := fun m => hst m N i j (hp.of_le_compact (hc P)) (hq.of_le_compact (hc Q)) hi hj
  obtain ⟨A,hA,_⟩ := (st m).1
  refine ⟨⟨m,A,hA⟩,fun m₂ D hD => ?_⟩
  have h := (st m₂).2 D hD
  exact ⟨h.1,h.2.1⟩

private theorem gallery (hc : StandardCompositionStatement.{u,v,r})
    (hl : FullLattice Λ) (hn : N.toSubgroup ≤ C.baseChart.L.chart.K)
    (hi : FixedBlock (C.chart P) e τ N i) (hj : FixedBlock (C.chart Q) e τ N j)
    {m : RadicalMeasure (C.chart P) (C.chart Q)} {A : IntertwinerFraction Λ H K}
    (hA : A.Continues (C.chart P) (C.chart Q) e τ m i j) :
    HasRootDenominator C.realize (Q.val \ P.val) A := by
  induction hncard : (Q.val \ P.val).card using Nat.strong_induction_on generalizing Q K with
  | h n ih =>
    by_cases hne : P = Q
    · subst Q
      exact diagonal hj.1 hA
    obtain ⟨T,β,hb,hv,hsub,hβ,hnβ⟩ := last_crossing C.A.roots C.A.flat hne
    have hnot : β ∉ T.val \ P.val := fun h => hnβ (Finset.mem_sdiff.mp h).1
    have hlt : (T.val \ P.val).card < (Q.val \ P.val).card :=
      Finset.card_lt_card ⟨hsub,fun h => hnot (h hβ)⟩
    obtain ⟨l,k,hk⟩ := FixedBlock.exists_euclidean (C.chart T) e τ N (C.A.factor T)
    obtain ⟨⟨m₁,F',hf⟩,o₁⟩ := continuations hl hn hi hk
    obtain ⟨⟨m₂,G,hg⟩,o₂⟩ := continuations hl hn hk hj
    obtain ⟨g,hgline,rank⟩ := rankOneFraction C hl T Q _ hv.symm
    obtain ⟨z₀,_,hz₀⟩ := hg.1
    obtain ⟨D,hd,hdn,hsupp,_⟩ := rank τ m₂ k j hj.1 G hg z₀ hz₀
    have he : ∀ y ∈ D.den.support, ∃ c : ℝ, C.realize y.val = c • restrictedRoot a β := by
      intro y hy
      obtain ⟨c,hc'⟩ := (hgline y).mpr (hsupp y (Finset.mem_union_right _ hy))
      exact ⟨-c,by rw [hc',smul_neg,neg_smul]⟩
    have hdn' : D.den ≠ 0 := fun h => hdn (by simp [h, laurent])
    obtain ⟨of',df⟩ := o₁ m₁ F' hf
    obtain ⟨od,dd⟩ := o₂ m₂ D hd
    obtain ⟨oa,da⟩ := (continuations hl hn hi hj).2 m A hA
    let S := F'.regular ∩ (D.regular ∩ A.regular)
    have os : IsOpen S := of'.inter (od.inter oa)
    have ds : Dense S := df.inter_of_isOpen_right (dd.inter_of_isOpen_right da oa) (od.inter oa)
    obtain ⟨s,hs⟩ := ds.nonempty
    obtain ⟨c,hc₀,hcomp⟩ := hc C τ hl N hn S P T Q hb i k j F'.imaginary D.imaginary A.imaginary
      ⟨hi,hk,m₁,F',hf,fun _ h => h.1,fun _ _ => rfl⟩
      ⟨hk,hj,m₂,D,hd,fun _ h => h.2.1,fun _ _ => rfl⟩
      ⟨hi,hj,m,A,hA,fun _ h => h.2.2,fun _ _ => rfl⟩
    have hF : HasRootDenominator C.realize (T.val \ P.val) F' := by
      exact ih _ (hlt.trans_eq hncard) hk hf rfl
    refine HasRootDenominator.extend (D := D) (s := s) hF hsub hβ hnot hdn' he c hc₀ ?_
    filter_upwards [os.mem_nhds hs] with t ht
    exact ⟨ht.1,ht.2.1,ht.2.2,hcomp t ht⟩

end RationalChambers

/-- Factor by the last wall and continue the resulting Laurent identity globally. -/
theorem rootDenominator : RootDenominatorStatement.{u,v,r} := by
  intro hc F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ hl N hn P Q H K _ _ _ _ _ _ i j hi hj m A hA
  exact RationalChambers.gallery hc hl hn hi hj hA

end Langlands.Stabilization.Local.WeightedPadic
