import Langlands.Endoscopy.Weighted.ProjectedArcs

/-! # Absolute roots on a fixed Levi center -/

noncomputable section
open Classical Module
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard GMFamily Unramified LogGerm Characters
universe x y
variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (e : V ≃ₗ[ℝ] RealCocharacters D) {M : Set D.I} (h : InvariantCut σ M)
  {I : Type} [Fintype I] (b : Basis I ℤ (lattice e σ M))
  (hr : IsRootSet (relativeRoots e σ Set.univ))

namespace Characters

/-- Restrict an absolute root to the fixed center, retaining zero restrictions. -/
def rootLabel (i : D.I) : I → ℤ := b.repr (image e σ M (D.datum.root i))

omit [Fintype I] in
theorem rootLabel_action (g : Γ) (i : D.I) :
    rootLabel e b ((σ g).indexEquiv i) = rootLabel e b i := by
  have hi : D.datum.root ((σ g).indexEquiv i) = (σ g).weightEquiv (D.datum.root i) := by
    simp [RootPairing.Hom.root_weightMap_apply]
  have he : image e σ M (D.datum.root ((σ g).indexEquiv i)) =
      image e σ M (D.datum.root i) := by
    apply Subtype.ext
    apply ext_inner_right ℝ
    intro v
    rw [hi, inner_image, inner_image]
    exact v.val.property.2 g (ratMap D.X (D.datum.root i))
  rw [rootLabel, rootLabel, he]

omit [Fintype I] in
theorem rootLabel_opposite (i : D.I) :
    rootLabel e b (D.datum.reflectionPerm i i) = -rootLabel e b i := by
  rw [rootLabel, rootLabel, D.datum.root_reflectionPerm, D.datum.reflection_apply_self]
  unfold image
  rw [map_neg]
  exact congrArg DFunLike.coe (map_neg b.repr.toAddEquiv _)

end Characters

attribute [-instance] Fintype.decidablePiFintype

theorem characters_eq [Fintype D.I] :
    (h.rootCoordinates e b hr).characters = (Finset.univ.image (rootLabel e b)).erase 0 := by
  change ((relativeRoots e σ Set.univ).image (label e b)).erase 0 = _
  have hu : (Set.toFinite (Set.univ : Set D.I)).toFinset = Finset.univ := by ext; simp
  rw [relativeRoots, hu, Finset.image_image]
  congr 2
  exact funext (label_relativeRoot e b)

theorem characters_neg (α : I → ℤ) (ha : α ∈ (h.rootCoordinates e b hr).characters) :
    -α ∈ (h.rootCoordinates e b hr).characters := by
  let := Fintype.ofFinite D.I
  rw [h.characters_eq e b hr, Finset.mem_erase, Finset.mem_image] at ha ⊢
  obtain ⟨hne, i, _, rfl⟩ := ha
  exact ⟨neg_ne_zero.mpr hne, D.datum.reflectionPerm i i, Finset.mem_univ _,
    rootLabel_opposite e b i⟩

private theorem expansion (hs : SmallRootCoordinates (h.rootCoordinates e b hr).characters)
    (i : D.I) : ∃ c : Fin hs.choose → ℤ, (∀ j, (c j).natAbs ≤ 6) ∧
      ∀ k, rootLabel e b i k = ∑ j, c j * hs.choose_spec.choose j k := by
  let := Fintype.ofFinite D.I
  by_cases hz : rootLabel e b i = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  have hm : rootLabel e b i ∈ (h.rootCoordinates e b hr).characters := by
    rw [h.characters_eq e b hr]
    exact Finset.mem_erase.mpr ⟨hz, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨c, -, hc⟩ := hs.choose_spec.choose_spec.2 _ hm
  exact ⟨c, hc⟩

variable {J : Type} [Fintype J] {S' : Finset (J → ℤ)} {A : J → I → ℤ} (g : Γ)
  (hs : SmallRootCoordinates (h.rootCoordinates e b hr).characters)
  (hz : 0 ∉ S')
  (hl : ∀ j, ∃ v : I → ℤ, (∑ i, A j i * v i) ≠ 0 ∧
    ∀ k, k ≠ j → (∑ i, A k i * v i) = 0)
  (hn : ∀ α ∈ S', ∃ i, pullChar A α = restrictedNorm (σ g).indexEquiv (rootLabel e b) i ∨
    pullChar A α = 2 • restrictedNorm (σ g).indexEquiv (rootLabel e b) i)

/-- The permutation and the norm are taken on the absolute root indices.
The coefficient columns use the already grouped simple directions. -/
def restrictedCharacters : RestrictedCharacters (h.rootCoordinates e b hr).characters S' A where
  B := D.I
  roots := Fintype.ofFinite D.I
  θ := (σ g).indexEquiv
  E := Fin hs.choose
  rank := hs.choose
  Δ := hs.choose_spec.choose
  independent := hs.choose_spec.choose_spec.1
  orbit := some
  coeff i := (h.expansion e b hr hs i).choose
  mark i j := ((h.expansion e b hr hs i).choose j).natAbs
  bounds _ _ := le_rfl
  orbit_bounds i j := by simpa using (h.expansion e b hr hs i).choose_spec.1 j
  r := rootLabel e b
  restrict i k := by simpa using (h.expansion e b hr hs i).choose_spec.2 k
  invariant := rootLabel_action e b g
  source := by
    let := Fintype.ofFinite D.I
    rw [h.characters_eq e b hr]
    ext α
    simp only [Finset.mem_erase, Finset.mem_image]
  target := hz
  lifts := hl
  norms := hn

theorem restricted_card :
    Fintype.card (h.restrictedCharacters e b hr g hs hz hl hn).B = Nat.card D.I := by
  let := Fintype.ofFinite D.I
  exact Nat.card_eq_fintype_card.symm


open Langlands.CharZeroLocalField Langlands.LocalField

/-- Paired central shifts from the absolute root count and the ambient prime bound. -/
def restrictedArcs {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {rank dim : ℕ} (hb : ExponentialBound F rank dim)
    (hd : Nat.card D.I ≤ dim) : PairedArcs F (h.rootCoordinates e b hr).characters S' A :=
  (h.restrictedCharacters e b hr g hs hz hl hn).pairedArcs
    ((Nat.add_le_add_right ((h.restricted_card e b hr g hs hz hl hn).trans_le hd) 1).trans_lt
      hb.dim_add_one_lt) (.inr (h.characters_neg e b hr))

end Langlands.Endoscopy.Weighted.InvariantCut

open Langlands.Endoscopy.SimultaneousTransfer Langlands.CharZeroLocalField Langlands.LocalField
namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm OrbitalGerm
universe t v w e f g s d m x y a₁ a₂ a₃
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I J : Type} [Fintype I] [Fintype J]

namespace PinnedShifts
attribute [local instance] ProjectedChart.group ProjectedChart.normed ProjectedChart.inner
  ProjectedChart.finite
attribute [local instance] AuxiliaryRows.ClassLift.group AuxiliaryRows.ClassLift.top
  AuxiliaryRows.ClassLift.tg AuxiliaryRows.ClassLift.meas AuxiliaryRows.ClassLift.borel
  AuxiliaryRows.ClassLift.topX AuxiliaryRows.ClassLift.grp

variable [CharZero F]
    (twist : TwistedRootRestrictionStatement.{t,e,f,g,0})
    {D : InducedRegular.{t,v,w,t,e,t} F} {H : InducedClasses.{t,v,w,t,e,t,s,t} D}
    [TopologicalSpace H.K] [IsAlgClosed H.K] [T2Space H.K]
    [TopologicalSpace D.L.X] [TopologicalSpace D.L.X']
    [IsTopologicalGroup D.L.M'] [MeasurableSpace D.L.M'] [BorelSpace D.L.M']
    [SecondCountableTopology D.L.M'] [LocallyCompactSpace D.L.M']
    (V : PinnedShifts.{t,v,w,t,e,s,d} H I J)
    (T : ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      D.R H.ordinary D.dim V.S V.A.chart D.L.P V.Z V.labels.action)
    (U : ∀ n, ProjectedChart.{t,v,e,s,m,x,y,f,g,a₁,a₂,a₃}
      (D.aux n).ordinary (V.rows n).O D.dim V.S'
      (V.lift n).A.chart (V.lift n).P (V.lift n).M.z (V.lift n).M.σ)
    (cover : V.S ⊆ T.characters)

include twist V T U cover

set_option maxHeartbeats 1500000 in
/-- With the exact source arrangement the negative of every character occurs. -/
theorem compare_cut (hr : ∀ j, (D.sums j).endoscopic = (D.sums j).transferred)
    (δ : Dist D.B) (hδ : H.stable.OnFiniteOrbits δ) :
    H.ordinary.OnFiniteOrbits (D.L.T.dualMap δ) ∧
      (distributionTower D.tower D.aux).rE D.root D.D.coefficient δ =
        D.R.r (D.L.T.dualMap δ) :=
  V.compare_projected twist (.inr fun α ha => T.within
    (T.h.characters_neg T.E T.b T.hr α (cover ha))) T U hr δ hδ

end PinnedShifts
end Langlands.Endoscopy.Weighted.Unramified
