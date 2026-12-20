import Langlands.Endoscopy.TwistedGL.MainDiagramStatement
import Langlands.Endoscopy.TwistedGL.MatchedRowsProof
import Langlands.Endoscopy.TwistedGL.MiddleRectangleProof
import Langlands.Endoscopy.TwistedGL.PinnedRowsProof
import Langlands.Endoscopy.TwistedGL.PinnedValueProof
import Langlands.Endoscopy.TwistedGL.RightRectangleProof
import Langlands.Endoscopy.TwistedGL.RowImageIdentificationProof
import Langlands.Endoscopy.TwistedGL.StringProjectionProof
import Langlands.Endoscopy.TwistedGL.TwistedWeylProof
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness

/-! # The twisted GL operators on the standard projection -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining

universe u v z

namespace MainDiagram

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {K : Type z} [Field K] [Algebra K F.Carrier]
    {c : F.Carrier ≃ₐ[K] F.Carrier} {hc : c * c = 1}
    {hcont : letI := F.canonicalTopologicalData.topology; Continuous c}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ} {n : ℕ}

local notation "𝕋" => F.canonicalTopologicalData

section Values

variable {D E : BlockShape n} {π : Blocks.{u,max u v} F.canonicalTopologicalData D}
    {τ : Blocks.{u,max u v} F.canonicalTopologicalData E}
    {s : Fin D.length → ℂ} {t : Fin E.length → ℂ} {w : Equiv.Perm (Fin D.length)}

private theorem normalized_unique {R S : InducedMap 𝕋 D π s τ t}
    (hR : IsNormalizedTo.{u,v} F ψ ν w R) (hS : IsNormalizedTo.{u,v} F ψ ν w S) : R = S := by
  obtain ⟨_, _, _, A, hA, rfl⟩ := hR
  obtain ⟨_, _, _, B, hB, rfl⟩ := hS
  cases hA.unique hB
  rfl

private theorem normalized_reordering {A : ReorderingMap F D π s w}
    (hA : IsReorderingValue.{u,v} F D π s w ψ ν A) :
    IsNormalizedTo.{u,v} F ψ ν (B := permutedShape D w⁻¹) w A := by
  obtain ⟨R, hR, rfl⟩ := hA
  exact ⟨permutedShape_undoSort D w, permutedBlocks_undoSort_heq 𝕋 D w π,
    heq_of_eq (permutedParameter_undoSort D w s), R, hR, rfl⟩

private theorem normalized_original
    {A : InducedMap 𝕋 D π s (permutedBlocks w π) (permutedParameter w s)}
    (hA : IsNormalizedValue.{u,v} F ψ ν w π s A) : IsNormalizedTo.{u,v} F ψ ν w A := by
  refine ⟨rfl, HEq.rfl, HEq.rfl, A, hA, ?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  rfl

private theorem induce_bijective {π' : Blocks.{u,max u v} 𝕋 D}
    (e : BlockEquivalences 𝕋 D π' π) (s : Fin D.length → ℂ) :
    Function.Bijective (induceBlocks 𝕋 D π' π e s) := by
  let := (𝕋).topology
  exact ⟨inducedBlockMap_injective (T := 𝕋) (B := D) (π := π') (π' := π)
      (fun i => (e i).toIntertwiningMap) (fun i => (e i).toLinearEquiv.injective) s,
    inducedBlockMap_surjective (T := 𝕋) (B := D) (π := π') (π' := π)
      (fun i => (e i).toIntertwiningMap) (fun i => (e i).toLinearEquiv.surjective) s⟩

private theorem twisted {π' : Blocks.{u,max u v} 𝕋 D}
    (P : PinnedPullback F c hc hcont D π s) (e : BlockEquivalences 𝕋 D π' π)
    {R : InducedMap 𝕋 D.reverse (thetaBlocks F c hc hcont D π) (thetaParameter s) π' s}
    (hR : IsNormalizedTo.{u,v} F ψ ν (B := D.reverse) w R) (hbij : Function.Bijective R) :
    letI := (𝕋).topology
    let I := (induced 𝕋 D π s).representation
    let H := IsTwistedValue.{u,v,z} F c hc hcont ψ ν D π' π s w e
    (∃! U, H U) ∧ ∀ U, H U →
      (∀ g f, U (I g f) = I (glTwist c n hc g) (U f)) ∧
      ∀ f, U f = induceBlocks 𝕋 D π' π e s (R (P.equiv.toLinearEquiv f)) := by
  let := (𝕋).topology
  let Φ := induceBlocks 𝕋 D π' π e s
  let H := IsTwistedValue.{u,v,z} F c hc hcont ψ ν D π' π s w e
  have heq (U) (h : H U) : ∀ f, U f = Φ (R (P.equiv.toLinearEquiv f)) := by
    obtain ⟨Q, S, hS, h⟩ := h
    cases pinnedPullback_eq F c hc hcont P Q
    cases normalized_unique hR hS
    exact h
  constructor
  · let U := P.equiv.toLinearEquiv.trans ((LinearEquiv.ofBijective R.toLinearMap hbij).trans
      (LinearEquiv.ofBijective Φ.toLinearMap (induce_bijective e s)))
    refine ⟨U, ⟨P, R, hR, fun _ => rfl⟩, ?_⟩
    intro V hV
    exact LinearEquiv.ext (heq V hV)
  intro U hU
  refine ⟨?_, heq U hU⟩
  intro g f
  rw [heq U hU, heq U hU]
  have hP := repEquiv_apply P.equiv (glTwist c n hc g) f
  change P.equiv.toLinearEquiv ((induced 𝕋 D π s).representation
    (glTwist c n hc (glTwist c n hc g)) f) = _ at hP
  rw [glTwist_glTwist] at hP
  rw [hP, R.isIntertwining _ _, Φ.isIntertwining _ _]

end Values

section Descent

variable {B : BlockShape n} {S : BlockRefinement B}
    {δ' δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i)}
    {v₀ : ∀ i, Fin (S i).length → ℝ}
    {J' J : Blocks.{u,max u v} F.canonicalTopologicalData B}
    {q' : RowMaps F B S δ' v₀ J'} {q : RowMaps F B S δ v₀ J}
    {e : ∀ i, BlockEquivalences F.canonicalTopologicalData (S i) (δ' i) (δ i)}

private theorem descent_unique (hsur : ∀ i, Function.Surjective (q' i))
    {b b' : BlockEquivalences 𝕋 B J' J}
    (hb : IsRowDescent.{u,v} F B S δ' δ v₀ J' J q' q e b)
    (hb' : IsRowDescent.{u,v} F B S δ' δ v₀ J' J q' q e b') : b = b' := by
  let := (𝕋).topology
  funext i
  apply Representation.Equiv.toLinearEquiv_injective
  apply LinearEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := hsur i x
  obtain ⟨f, rfl⟩ := (yEquiv 𝕋 (S i) (δ' i) (v₀ i)).symm.toLinearEquiv.surjective y
  exact (hb i f).trans (hb' i f).symm

set_option maxHeartbeats 4600000 in
private theorem descend (hId : RowImageIdentificationStatement.{u,v})
    (hRight : RightRectangleStatement.{u,v}) (hn : 0 < n)
    (hδ' : TemperedRows F B S δ') (hδ : TemperedRows F B S δ)
    (hv : ∀ i, StrictAnti (v₀ i)) (hJ' : UnitaryRowQuotients F B S δ' v₀ J')
    (hsur : ∀ i, Function.Surjective (q' i))
    (e : ∀ i, BlockEquivalences 𝕋 (S i) (δ' i) (δ i))
    {Q : RowFamilies F B S δ (rowReversals B S)}
    (hQ : RegularRows F B S δ (rowReversals B S) v₀ ψ ν Q)
    {r : Equiv.Perm (Fin (B.flatten S).length)}
    {A : ReorderingMap F (B.flatten S) (firstBlocks F B S δ) (firstParameter B S v₀) r}
    (hA : IsReorderingValue.{u,v} F (B.flatten S) (firstBlocks F B S δ)
      (firstParameter B S v₀) r ψ ν A) :
    let L := rowImages.{u,v} F B S δ v₀ Q
    let π' := firstBlocks F B S δ'
    let π := firstBlocks F B S δ
    let s := firstParameter B S v₀
    let a := firstEquivalences.{u,v} F B S δ' δ e
    let Φ := induceBlocks 𝕋 (permutedShape (B.flatten S) r⁻¹) (permutedBlocks r⁻¹ π')
      (permutedBlocks r⁻¹ π) (reorderedEquivalences 𝕋 (B.flatten S) π' π a r)
      (permutedParameter (B := B.flatten S) r⁻¹ s)
    let H := IsRowDescent.{u,v} F B S δ' δ v₀ J' L q' (imageRowMaps.{u,v} F B S δ v₀ Q) e
    (∃! b, H b) ∧ ∀ b, H b →
      ∃ A', IsReorderingValue.{u,v} F (B.flatten S) π' s r ψ ν A' ∧
        ∀ f, langlandsProjection.{u,v} F B S δ v₀ Q r A (Φ f) =
          induceBlocks 𝕋 B J' L b 0 (fromRows.{u,v} F B S δ' v₀ J' q' 0 (A' f)) := by
  let := (𝕋).topology
  have hweak := fun i => (hv i).antitone
  obtain ⟨Q', hQ'⟩ := (rowQuotientFactorization.{u,v} F ψ ν B S δ' (rowReversals B S) v₀
    hδ' hweak).1
  obtain ⟨⟨j, hj, _⟩, hjq⟩ := hId F ψ ν hn B S δ' v₀ Q' J' q' hδ' hv hJ' hQ' hsur
  obtain ⟨⟨k, hk, _⟩, hkq⟩ := hRight F ψ ν B S δ' δ v₀ Q' Q e r hδ' hδ hweak hQ' hQ
  let L := rowImages.{u,v} F B S δ v₀ Q
  let L' := rowImages.{u,v} F B S δ' v₀ Q'
  let b : BlockEquivalences 𝕋 B J' L := fun i => (j i).trans (k i)
  have hb : IsRowDescent.{u,v} F B S δ' δ v₀ J' L q' (imageRowMaps.{u,v} F B S δ v₀ Q) e b := by
    intro i _ f
    exact (congrArg (k i).toLinearEquiv (hj i _)).trans (hk i f)
  refine ⟨⟨b, hb, fun b' hb' => descent_unique hsur hb' hb⟩, ?_⟩
  intro b' hb'
  have he : b' = b := descent_unique hsur hb' hb
  subst b'
  obtain ⟨⟨A', hA', _⟩, hrect⟩ := hkq k hk A hA
  refine ⟨A', hA', ?_⟩
  intro f
  have hcomp (x : induced 𝕋 B J' 0) : induceBlocks 𝕋 B J' L b 0 x =
      induceBlocks 𝕋 B L' L k 0 (induceBlocks 𝕋 B J' L' j 0 x) :=
    inducedBlockMap_comp 𝕋 (B := B) (π₁ := J') (π₂ := L') (π₃ := L)
      (fun i => (j i).toIntertwiningMap) (fun i => (k i).toIntertwiningMap) 0 x
  exact ((hrect A' hA').2.2.2.2.2 f).trans ((hcomp _).trans
    (congrArg (induceBlocks 𝕋 B L' L k 0) (hjq j hj 0 (A' f)))).symm

end Descent

section Middle

/- Compare the middle rectangle with a choice of models for its six vertices.
The two vertical reorderings may be given in advance. -/
set_option maxHeartbeats 4000000 in
private theorem align
    {B D : BlockShape n} {J : Blocks.{u,max u v} 𝕋 B} {π : Blocks.{u,max u v} 𝕋 D}
    {s : Fin D.length → ℂ} {σ : Equiv.Perm (Fin B.length)}
    {τ r r' : Equiv.Perm (Fin D.length)}
    {d : InducedMap 𝕋 D π s J 0}
    {d' : InducedMap 𝕋 (permutedShape D τ) (permutedBlocks τ π) (permutedParameter τ s)
      (permutedBlocks σ J) (permutedParameter σ 0)}
    (hm : MiddleRectangle.{u,v} F ψ ν B D J π s σ τ r r' d d')
    {C D₁ D₂ E₁ E₂ : BlockShape n}
    {L : Blocks.{u,max u v} 𝕋 C} {t : Fin B.length → ℂ}
    {π₁ : Blocks.{u,max u v} 𝕋 D₁} {s₁ : Fin D₁.length → ℂ}
    {π₂ : Blocks.{u,max u v} 𝕋 D₂} {s₂ : Fin D₂.length → ℂ}
    {κ₁ : Blocks.{u,max u v} 𝕋 E₁} {v₁ : Fin E₁.length → ℂ}
    {κ₂ : Blocks.{u,max u v} 𝕋 E₂} {v₂ : Fin E₂.length → ℂ}
    {q₁ : InducedMap 𝕋 D₁ π₁ s₁ J t} {q₂ : InducedMap 𝕋 D₂ π₂ s₂ L 0}
    {a₁ : InducedMap 𝕋 E₁ κ₁ v₁ π₁ s₁} {a₂ : InducedMap 𝕋 E₂ κ₂ v₂ π₂ s₂}
    {w u₁ : Equiv.Perm (Fin E₁.length)} {u₂ : Equiv.Perm (Fin E₂.length)}
    (hC : permutedShape B σ = C) (hL : HEq (permutedBlocks σ J) L) (ht : t = 0)
    (hD₁ : D = D₁) (hπ₁ : HEq π π₁) (hs₁ : HEq s s₁)
    (hD₂ : permutedShape D τ = D₂) (hπ₂ : HEq (permutedBlocks τ π) π₂)
    (hs₂ : HEq (permutedParameter (B := D) τ s) s₂)
    (hE₁ : permutedShape D r⁻¹ = E₁) (hκ₁ : HEq (permutedBlocks r⁻¹ π) κ₁)
    (hv₁ : HEq (permutedParameter (B := D) r⁻¹ s) v₁)
    (hE₂ : permutedShape (permutedShape D τ) r'⁻¹ = E₂)
    (hκ₂ : HEq (permutedBlocks (B := permutedShape D τ) r'⁻¹ (permutedBlocks τ π)) κ₂)
    (hv₂ : HEq (permutedParameter (B := permutedShape D τ) r'⁻¹ (permutedParameter τ s)) v₂)
    (hq₁ : HEq d q₁) (hq₂ : HEq d' q₂)
    (hw : HEq (r'⁻¹ * τ * r) w) (hu₁ : HEq r u₁) (hu₂ : HEq r' u₂)
    (ha₁ : IsNormalizedTo.{u,v} F ψ ν u₁ a₁) (ha₂ : IsNormalizedTo.{u,v} F ψ ν u₂ a₂) :
    ∃ (U : InducedMap 𝕋 E₁ κ₁ v₁ κ₂ v₂) (R : InducedMap 𝕋 B J t L 0),
      IsNormalizedTo.{u,v} F ψ ν w U ∧ IsNormalizedTo.{u,v} F ψ ν σ R ∧
      Function.Bijective U ∧ Function.Bijective R ∧ ∀ f, q₂ (a₂ (U f)) = R (q₁ (a₁ f)) := by
  subst C D₁ D₂ E₁ E₂ t
  cases hL
  cases hπ₁
  cases hs₁
  cases hπ₂
  cases hs₂
  cases hκ₁
  cases hv₁
  cases hκ₂
  cases hv₂
  cases hq₁
  cases hq₂
  cases hw
  cases hu₁
  cases hu₂
  obtain ⟨⟨U, hU, _⟩, ⟨R, hR, _⟩, ⟨A, hA, _⟩, ⟨A', hA', _⟩, h⟩ := hm
  obtain ⟨hb, hb', he⟩ := h U R hU hR
  have ha := normalized_unique (normalized_reordering hA) ha₁
  have ha' := normalized_unique (normalized_reordering hA') ha₂
  subst a₁ a₂
  exact ⟨U, R, hU, normalized_original hR, hb, hb', he A A' hA hA'⟩

private theorem lift_order {a b : ℕ} (h : a = b) (r : Equiv.Perm (Fin b)) :
    ∃ l : Equiv.Perm (Fin a), HEq l r := by
  subst a
  exact ⟨r, HEq.rfl⟩

private theorem lift_sorted {a b : ℕ} (h : a = b) {s : Fin a → ℂ} {t : Fin b → ℂ}
    (hs : HEq s t) {l : Equiv.Perm (Fin a)} {r : Equiv.Perm (Fin b)} (hr : HEq l r)
    (ho : Antitone (fun i => (t (r i)).re)) : Antitone (fun i => (s (l i)).re) := by
  subst a
  cases hs
  cases hr
  exact ho

private theorem lift_product {a b : ℕ} (h : a = b) {l m k : Equiv.Perm (Fin a)}
    {r s t : Equiv.Perm (Fin b)} (hl : HEq l r) (hm : HEq m s) (hk : HEq k t) :
    HEq (l⁻¹ * m * k) (r⁻¹ * s * t) := by
  subst a
  cases hl
  cases hm
  cases hk
  rfl

private theorem sorted_models {D E : BlockShape n} (hD : D = E)
    {π : Blocks.{u,max u v} 𝕋 D} {κ : Blocks.{u,max u v} 𝕋 E} (hπ : HEq π κ)
    {s : Fin D.length → ℂ} {t : Fin E.length → ℂ} (hs : HEq s t)
    {l : Equiv.Perm (Fin D.length)} {r : Equiv.Perm (Fin E.length)} (hl : HEq l r) :
    permutedShape D l⁻¹ = permutedShape E r⁻¹ ∧
    HEq (permutedBlocks l⁻¹ π) (permutedBlocks r⁻¹ κ) ∧
    HEq (permutedParameter (B := D) l⁻¹ s) (permutedParameter (B := E) r⁻¹ t) := by
  subst E
  cases hπ
  cases hs
  cases hl
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private theorem reflected_sorted {m : ℕ} {s : Fin m → ℂ} {r : Equiv.Perm (Fin m)}
    (h : Antitone (fun i => (s (r i)).re)) :
    Antitone (fun i => (thetaParameter s (thetaWeyl r i)).re) := by
  intro i j hij
  simp only [thetaParameter, thetaWeyl_apply, Fin.rev_rev, Complex.neg_re, neg_le_neg_iff]
  exact h (Fin.rev_le_rev.mpr hij)

private theorem reflected_models (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := (𝕋).topology; Continuous c)
    (D : BlockShape n) (π : Blocks.{u,max u v} 𝕋 D) (s : Fin D.length → ℂ)
    (r : Equiv.Perm (Fin D.length)) :
    let E := permutedShape D r⁻¹
    permutedShape D.reverse (thetaWeyl r)⁻¹ = E.reverse ∧
    HEq (permutedBlocks (B := D.reverse) (thetaWeyl r)⁻¹ (thetaBlocks F c hc hcont D π))
      (thetaBlocks F c hc hcont E (permutedBlocks r⁻¹ π)) ∧
    HEq (permutedParameter (B := D.reverse) (thetaWeyl r)⁻¹ (thetaParameter s))
      (thetaParameter (permutedParameter (B := D) r⁻¹ s)) := by
  have hw : (thetaWeyl r)⁻¹ = thetaWeyl r⁻¹ := by ext; rfl
  dsimp only
  erw [hw]
  exact ⟨permutedShape_reverse_thetaWeyl D r⁻¹,
    permutedBlocks_thetaBlocks_heq F c hc hcont D π r⁻¹,
    permutedParameter_thetaParameter_heq D r⁻¹ s⟩

private theorem transport_apply {D B : BlockShape n} {π : Blocks.{u,max u v} 𝕋 D}
    {J : Blocks.{u,max u v} 𝕋 B} {s : Fin D.length → ℂ}
    (P : PinnedPullback F c hc hcont D π s) (Q : PinnedPullback F c hc hcont B J 0)
    (d : InducedMap 𝕋 D π s J 0) (f : induced 𝕋 D π s) :
    PinnedPullback.transport P Q d (P.equiv.toLinearEquiv f) = Q.equiv.toLinearEquiv (d f) := by
  let := (𝕋).topology
  change Q.equiv.toLinearEquiv (d (P.equiv.toLinearEquiv.symm (P.equiv.toLinearEquiv f))) = _
  rw [LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 4800000 in
private theorem compare
    {B D : BlockShape n} {π' π : Blocks.{u,max u v} 𝕋 D} {J' J : Blocks.{u,max u v} 𝕋 B}
    {s : Fin D.length → ℂ} {r ρ : Equiv.Perm (Fin D.length)} {σ : Equiv.Perm (Fin B.length)}
    {A : ReorderingMap F D π s r} {A' : ReorderingMap F D π' s r}
    {d : InducedMap 𝕋 D π s J 0} {d' : InducedMap 𝕋 D π' s J' 0}
    (e : BlockEquivalences 𝕋 D π' π) (b : BlockEquivalences 𝕋 B J' J)
    (hψ : letI := (𝕋).topology; ∀ x, ψ (c x) = ψ x)
    (hπ : ∀ i, letI := (𝕋).topology; (π i).representation.IsIrreducible ∧
      (π i).IsAdmissible ∧ (𝕋).IsTempered (π i).representation)
    (hs : Antitone (fun i => (s (r i)).re))
    (hA : IsReorderingValue.{u,v} F D π s r ψ ν A)
    (hA' : IsReorderingValue.{u,v} F D π' s r ψ ν A')
    (hright : ∀ f, d (A (induceBlocks 𝕋 (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π')
        (permutedBlocks r⁻¹ π) (reorderedEquivalences 𝕋 D π' π e r)
        (permutedParameter (B := D) r⁻¹ s) f)) = induceBlocks 𝕋 B J' J b 0 (d' (A' f)))
    {D₀ : BlockShape n} {π₀ : Blocks.{u,max u v} 𝕋 D₀} {s₀ : Fin D₀.length → ℂ}
    {τ : Equiv.Perm (Fin D₀.length)}
    {d₀ : InducedMap 𝕋 D₀ π₀ s₀ (thetaBlocks F c hc hcont B J) 0}
    {d₀' : InducedMap 𝕋 (permutedShape D₀ τ) (permutedBlocks τ π₀) (permutedParameter τ s₀)
      (permutedBlocks (B := B.reverse) σ (thetaBlocks F c hc hcont B J))
      (permutedParameter (B := B.reverse) σ 0)}
    (hB : permutedShape B.reverse σ = B)
    (hJ : HEq (permutedBlocks (B := B.reverse) σ (thetaBlocks F c hc hcont B J)) J')
    (hτ : HEq τ ρ) (hD₁ : D₀ = D.reverse)
    (hπ₁ : HEq π₀ (thetaBlocks F c hc hcont D π)) (hs₁ : HEq s₀ (thetaParameter s))
    (hD₂ : permutedShape D₀ τ = D) (hπ₂ : HEq (permutedBlocks τ π₀) π')
    (hs₂ : HEq (permutedParameter (B := D₀) τ s₀) s)
    (hd₁ : ∀ (P : PinnedPullback F c hc hcont D π s) (Q : PinnedPullback F c hc hcont B J 0),
      HEq d₀ (PinnedPullback.transport P Q d))
    (hd₂ : HEq d₀' d')
    (hm : ∀ l m : Equiv.Perm (Fin D₀.length),
      Antitone (fun i => (s₀ (l i)).re) → Antitone (fun i => (s₀ (τ⁻¹ (m i))).re) →
      MiddleRectangle.{u,v} F ψ ν B.reverse D₀ (thetaBlocks F c hc hcont B J) π₀ s₀
        σ τ l m d₀ d₀') :
    letI := (𝕋).topology
    ComparesProjection.{u,v,z} F c hc hcont ψ ν B (permutedShape D r⁻¹) J' J
      (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π) (permutedParameter (B := D) r⁻¹ s)
      σ (r⁻¹ * ρ * thetaWeyl r) b (reorderedEquivalences 𝕋 D π' π e r)
      (Representation.IntertwiningMap.comp d A) := by
  let := (𝕋).topology
  have hlen : D₀.length = D.length :=
    show D₀.length = D.reverse.length from congrArg BlockShape.length hD₁
  obtain ⟨l, hl⟩ := lift_order hlen (thetaWeyl r)
  obtain ⟨m, hm'⟩ := lift_order hlen r
  have hmid := hm l m (lift_sorted hlen hs₁ hl (reflected_sorted hs))
    (lift_sorted hlen hs₂ hm' hs)
  obtain ⟨hE₁, hκ₁, hv₁⟩ := sorted_models.{u,v} hD₁ hπ₁ hs₁ hl
  obtain ⟨hE, hκ, hv⟩ := reflected_models.{u,v,z} c hc hcont D π s r
  obtain ⟨hE₂, hκ₂, hv₂⟩ := sorted_models.{u,v} hD₂ hπ₂ hs₂ hm'
  let P₂ := pinnedChoice F c hc hcont (permutedShape D r⁻¹)
    (permutedBlocks r⁻¹ π) (permutedParameter (B := D) r⁻¹ s)
  let P := pinnedChoice F c hc hcont D π s
  let Q := pinnedChoice F c hc hcont B J 0
  obtain ⟨Aθ, hAθ, hPA⟩ := pinnedValue.{u,v,z} F c hc hcont ψ ν
    (B := permutedShape D r⁻¹) r A hψ (fun i => hπ ((r⁻¹)⁻¹ i)) (normalized_reordering hA)
  have hzero : thetaParameter (0 : Fin B.length → ℂ) = 0 := by
    funext i
    exact neg_zero
  obtain ⟨U, R, hU, hR, hu, hr, he⟩ := align.{u,v} hmid
    (q₁ := PinnedPullback.transport P Q d) (q₂ := d') (a₁ := Aθ) (a₂ := A')
    (w := r⁻¹ * ρ * thetaWeyl r) (u₁ := thetaWeyl r) (u₂ := r)
    hB hJ hzero hD₁ hπ₁ hs₁ hD₂ hπ₂ hs₂ (hE₁.trans hE) (hκ₁.trans hκ)
    (hv₁.trans hv) hE₂ hκ₂ hv₂ (hd₁ P Q) hd₂ (lift_product hlen hm' hτ hl) hl hm'
    hAθ (normalized_reordering hA')
  obtain ⟨hu', hUP⟩ := twisted.{u,v,z} P₂ (reorderedEquivalences 𝕋 D π' π e r) hU hu
  obtain ⟨hr', hRQ⟩ := twisted.{u,v,z} Q b hR hr
  refine ⟨hu', hr', ?_⟩
  intro X Y hx hy
  obtain ⟨hxg, hx'⟩ := hUP X hx
  obtain ⟨hyg, hy'⟩ := hRQ Y hy
  refine ⟨hxg, hyg, ?_⟩
  intro f
  change d (A (X f)) = Y (d (A f))
  rw [hx', hy', hright, he, hPA P₂ P, transport_apply]

end Middle

set_option maxHeartbeats 6000000 in
private theorem diagram (hId : RowImageIdentificationStatement.{u,v})
    (hRight : RightRectangleStatement.{u,v}) (hPins : PinnedRowsStatement.{u,v,z})
    (hMiddle : MiddleRectangleStatement.{u,v}) (hn : 0 < n)
    {B : BlockShape n} {S : BlockRefinement B}
    {δ' δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i)}
    {v₀ : ∀ i, Fin (S i).length → ℝ} {J' : Blocks.{u,max u v} 𝕋 B}
    {q' : RowMaps F B S δ' v₀ J'}
    {σ : Equiv.Perm (Fin B.length)} {ρ r : Equiv.Perm (Fin (B.flatten S).length)}
    {Q : RowFamilies F B S δ (rowReversals B S)}
    {A : ReorderingMap F (B.flatten S) (firstBlocks F B S δ) (firstParameter B S v₀) r}
    (hψ : letI := (𝕋).topology; ∀ x, ψ (c x) = ψ x)
    (hδ : TemperedRows F B S δ) (hδ' : TemperedRows F B S δ')
    (hv : ∀ i, StrictAnti (v₀ i))
    (hs : Antitone (fun i => (firstParameter B S v₀ (r i)).re))
    (hJ : UnitaryRowQuotients F B S δ v₀ (rowImages.{u,v} F B S δ v₀ Q))
    (hJ' : UnitaryRowQuotients F B S δ' v₀ J') (hsur : ∀ i, Function.Surjective (q' i))
    (hQ : RegularRows F B S δ (rowReversals B S) v₀ ψ ν Q)
    (hA : IsReorderingValue.{u,v} F (B.flatten S) (firstBlocks F B S δ)
      (firstParameter B S v₀) r ψ ν A)
    (hB : permutedShape B.reverse σ = B)
    (hρ : HEq (refinedPermutation B.reverse (thetaRefinement B S) σ) ρ)
    (hD : permutedShape (B.reverse.flatten (thetaRefinement B S))
      (refinedPermutation B.reverse (thetaRefinement B S) σ) = B.flatten S)
    (hmatch : IsMatchedRows.{u,v,z} F c hc hcont B S δ v₀ (rowImages.{u,v} F B S δ v₀ Q) σ
      (imageRowMaps.{u,v} F B S δ v₀ Q) δ' J' q')
    (hproj : MatchedProjections.{u,v,z} F c hc hcont B S δ v₀ (rowImages.{u,v} F B S δ v₀ Q) σ
      (imageRowMaps.{u,v} F B S δ v₀ Q) δ' J' q')
    (e : ∀ i, BlockEquivalences 𝕋 (S i) (δ' i) (δ i)) :
    TwistedDiagram.{u,v,z} F c hc hcont ψ ν B S δ' δ v₀ J' (rowImages.{u,v} F B S δ v₀ Q)
      q' (imageRowMaps.{u,v} F B S δ v₀ Q) e σ ρ r (langlandsProjection.{u,v} F B S δ v₀ Q r A) := by
  let := (𝕋).topology
  obtain ⟨hex, hright⟩ := descend.{u,v} hId hRight hn hδ' hδ hv hJ' hsur e hQ hA
  refine ⟨hex, ?_⟩
  intro b hb
  obtain ⟨A', hA', hcomm⟩ := hright b hb
  let J := rowImages.{u,v} F B S δ v₀ Q
  let q := imageRowMaps.{u,v} F B S δ v₀ Q
  let Sθ := thetaRefinement B S
  let δθ := thetaRowBlocks.{u,v,z} F c hc hcont B S δ
  let vθ := thetaOffsets B S v₀
  let Jθ := thetaBlocks F c hc hcont B J
  obtain ⟨hD₁, hπ₁, hs₁, ht, hvθ, hu, hpin⟩ := hPins F c hc hcont B S δ v₀ J
  obtain ⟨⟨qθ, hqθ, _⟩, htrans⟩ := hpin q
  obtain ⟨hπ₂, hs₂, hperm⟩ := hproj
  have hmid := hMiddle F ψ ν B.reverse Sθ δθ vθ Jθ (ht hδ) (hvθ hv) (hu hJ) qθ σ
  refine compare.{u,v,z} (A := A) (A' := A') (d := fromRows.{u,v} F B S δ v₀ J q 0)
    (d' := fromRows.{u,v} F B S δ' v₀ J' q' 0)
    (d₀ := fromRows.{u,v} F B.reverse Sθ δθ vθ Jθ qθ 0)
    (d₀' := fromPermutedRows.{u,v} F B.reverse Sθ δθ vθ Jθ qθ σ 0)
    (ρ := ρ) (σ := σ) (τ := refinedPermutation B.reverse Sθ σ)
    (firstEquivalences.{u,v} F B S δ' δ e) b hψ ?_ hs hA hA' hcomm hB hmatch.2.1 hρ
    hD₁ hπ₁ hs₁ hD hπ₂ hs₂ (htrans qθ hqθ).2 (hperm qθ hqθ) hmid
  intro i
  let x := (B.flattenBlockEquiv S).symm i
  exact hδ x.1 x.2

set_option maxHeartbeats 5000000 in
private theorem assemble (hRows : MatchedRowsStatement.{u,v,z})
    (hId : RowImageIdentificationStatement.{u,v}) (hRight : RightRectangleStatement.{u,v})
    (hPins : PinnedRowsStatement.{u,v,z}) (hMiddle : MiddleRectangleStatement.{u,v}) :
    MainDiagramStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont ψ ν n hn B X τ σ hψ hτ hσ
  let := F.canonicalTopologicalData.topology
  obtain ⟨hv, _, hs, hδ, ⟨Y, hY⟩, hQ, hA, hreal⟩ := stringProjection.{u,v} F ψ ν hn X τ hτ
  obtain ⟨_, hD, _, _, ρ, hρ, _, _, _, _, _, hw, _⟩ := twistedWeyl X σ hσ
  refine ⟨hQ, hA, ρ, hρ, hw, ?_⟩
  intro Q A hQ' hA'
  let δ := X.weightBlocks F τ
  let J := rowImages.{u,v} F B X.rows δ X.rowWeights Q
  let q := imageRowMaps.{u,v} F B X.rows δ X.rowWeights Q
  obtain ⟨_, _, _, hJ, _, _, hstd⟩ := hreal Y hY Q hQ'
  obtain ⟨hex, hmatched⟩ := (hRows F c hc hcont X σ hσ).2.2 δ J q
  refine ⟨hstd A hA', hex, ?_⟩
  intro δ' J' q' hmatch e
  obtain ⟨ht, hu, hsur, hproj⟩ := hmatched δ' J' q' hmatch
  have hq : ∀ i, Function.Surjective (q i) :=
    localImageQuot_surjective F.canonicalTopologicalData B X.rows δ (rowReversals B X.rows)
      X.rowWeights Q
  exact diagram.{u,v,z} hId hRight hPins hMiddle hn (ρ := ρ) (σ := σ) hψ hδ (ht hδ) hv hs
    hJ (hu hJ) (hsur hq) hQ' hA' hσ.1 hρ hD hmatch hproj e

end MainDiagram

/-- AGIKMS, Theorem 3.4.2. The twisted GL diagram commutes on the standard projection. -/
theorem mainDiagram : MainDiagramStatement.{u,v,z} :=
  MainDiagram.assemble.{u,v,z} matchedRows rowImageIdentification rightRectangle
    pinnedRows middleRectangle

end Langlands.Endoscopy.TwistedGL
