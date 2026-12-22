import Langlands.Endoscopy.Tempered.ProjectedProductStatement
import Langlands.Endoscopy.Generic.TableCoordinatesProof
import Langlands.Endoscopy.Generic.DescentProof
import Langlands.Endoscopy.Generic.ConnectedDistribution
import Langlands.Endoscopy.Generic.ExternalTraceProof

/-! # Traces on the averaged endoscopic product -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous HarmonicAnalysis MeasureTheory Generic Generic.ClassicalPacket Langlands.Endoscopy.Classification

universe u v w i g r o a j b h z e G f t

namespace TablePlace

/-- Pull a test back along the chart and extend it by zero off the identity component. -/
private abbrev chartLift (L : LocalGroup.{g}) {H : Type h} [Group H] [TopologicalSpace H]
    (c : H ≃ₜ* connected L) (x : SchwartzBruhat H) : SchwartzBruhat L.X :=
  SchwartzBruhat.extendZero (U := (connected L : Set L.X)) L.identity.isOpen
    (Hecke.TestFunction.pullback c.symm.toHomeomorph x)

/-- On an averaged test, the full packet form with vanishing Arthur element is the sum of
the connected character values. -/
private theorem projected_factor {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {P : ECR.Parameter.{u,v,w,i} B.C}
    {X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S P}
    (V : TableChart B X X.w₀) (hp : P.sArthur = 0) (x : SchwartzBruhat X.G) :
    packetAtZero B P (X.full X.w₀) (chartLift (B.Y.group P.group) V.β (outerAverage V.c x)) =
      ∑ a, X.θ (outerAverage V.c x) a := by
  obtain ⟨k, rfl⟩ := V.key
  obtain ⟨U, _, ht, hc⟩ := (tableCoordinates B k X X.w₀ V.onto).2 V.β V.measure V.c
    V.involutive V.fibre
  let L := X.labels X.w₀
  have h := (((connectedDistribution (B.P k)).2.2 L.q L.presents).2
    (X.full X.w₀) L.packet L.ρ hp L.pairing _ _ (U.reads x)).1
  rw [hc, ht, ← packetAtZero_apply] at h
  exact h

/-- Zero extension along the product chart of a pure tensor is the tensor of the two zero
extensions. -/
private theorem chart_tensor (L R : LocalGroup.{g})
    {H J : Type h} [Group H] [TopologicalSpace H] [Group J] [TopologicalSpace J]
    (c : H ≃ₜ* connected L) (d : J ≃ₜ* connected R)
    (x : SchwartzBruhat H) (y : SchwartzBruhat J) :
    pairExtension L R (factorChart L R c d) (SchwartzBruhat.tensor x y) =
      SchwartzBruhat.tensor (chartLift L c x) (chartLift R d y) := by
  ext q
  unfold pairExtension
  rw [LinearMap.comp_apply]
  change _ = chartLift L c x q.1 * chartLift R d y q.2
  unfold chartLift
  by_cases h : q ∈ connectedPair L R
  · erw [SchwartzBruhat.extendZero_apply_of_mem
      (U := (connectedPair L R : Set (L.X × R.X))) _ _ h]
    rw [SchwartzBruhat.extendZero_apply_of_mem _ _ h.1,
      SchwartzBruhat.extendZero_apply_of_mem _ _ h.2]
    rfl
  · erw [SchwartzBruhat.extendZero_apply_of_not_mem
      (U := (connectedPair L R : Set (L.X × R.X))) _ _ h]
    by_cases hx : q.1 ∈ connected L
    · have hy : q.2 ∉ connected R := fun h' => h ⟨hx,h'⟩
      rw [SchwartzBruhat.extendZero_apply_of_not_mem _ _ hy, mul_zero]
    · rw [SchwartzBruhat.extendZero_apply_of_not_mem _ _ hx, zero_mul]

/-- A tensor expansion of a test gives one of its independent average, factor by factor. -/
private theorem projected_expansion {H J : Type h} [Group H] [TopologicalSpace H]
    [Group J] [TopologicalSpace J] (c : H ≃ₜ* H) (d : J ≃ₜ* J)
    (s : SchwartzBruhat (H × J)) {n : ℕ} (x : Fin n → SchwartzBruhat H)
    (y : Fin n → SchwartzBruhat J) (hs : ∀ p q, s (p,q) = ∑ i, x i p * y i q) (z : H × J) :
    projectPair c d s z = ∑ i, outerAverage c (x i) z.1 * outerAverage d (y i) z.2 := by
  rcases z with ⟨p,q⟩
  have ha {M : Type h} [Group M] [TopologicalSpace M] (a : M ≃ₜ* M)
      (t : SchwartzBruhat M) (w : M) :
      outerAverage a t w = (2 : ℂ)⁻¹ * (t w + t (a.symm w)) := rfl
  simp only [projectPair, ha]
  change (2 : ℂ)⁻¹ * (2⁻¹ * (s (p,q) + s (c.symm p,q)) +
    2⁻¹ * (s (p,d.symm q) + s (c.symm p,d.symm q))) = _
  simp only [hs, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Changing the chart of the ordered pair by a pullback does not change the extension. -/
private theorem same_extension (L R : LocalGroup.{g}) {U : Type G} [Group U]
    [TopologicalSpace U] {Z : Type h} [Group Z] [TopologicalSpace Z]
    (δ : U ≃ₜ* connectedPair L R) (β : Z ≃ₜ* connectedPair L R) (s : SchwartzBruhat Z) :
    pairExtension L R δ (Hecke.TestFunction.pullback (δ.trans β.symm).toHomeomorph s) =
    pairExtension L R β s := by
  unfold pairExtension
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  congr 1
  ext y
  change s (β.symm (δ (δ.symm y))) = s (β.symm y)
  rw [δ.apply_symm_apply]

end TablePlace
open TablePlace

theorem projectedProduct : ProjectedProductStatement.{u,v,w,i,g,r,o,a,j,b,h,z,e,G,f,t} := by
  intro P hp ht F _ _ _ _ _ X Y hx hy A V N β σ
  have htw : TwistDimensions P.B.C := fun η hη _ d =>
    ⟨P.B.twist_dim η hη d, P.B.twist_arthur η hη d⟩
  have h0 : TemperedBlocks (P.B.P P.x) := hp.2.mp ht
  have he := split_blocks (P := P.B.P P.x) (P.p.component P.z)
  have hpos := factor_tempered htw P.pair.split.pos (by rw [← he]; exact le_self_add) h0
  have hneg := factor_tempered htw P.pair.split.neg (by rw [← he]; exact le_add_self) h0
  have trace (s : SchwartzBruhat (X.G × Y.G)) :
      P.productForm (pairExtension P.positiveGroup P.negativeGroup β (projectPair V.c N.c s)) =
        σ (projectPair V.c N.c s) := by
    obtain ⟨n,x,y,hs⟩ := SchwartzBruhat.exists_tensor_expansion s
    let x' := fun i => outerAverage V.c (x i)
    let y' := fun i => outerAverage N.c (y i)
    have hz := projected_expansion V.c N.c s x y hs
    have hexp : projectPair V.c N.c s = ∑ i, SchwartzBruhat.tensor (x' i) (y' i) := by
      ext u
      rw [Submodule.coe_sum, Finset.sum_apply]
      exact hz u
    have char (d : X.Q.I × Y.Q.I) :
        Character.distribution (X.μ.prod Y.μ) ((A.characters X Y).rep d)
          ((A.characters X Y).adm d) (projectPair V.c N.c s) =
        ∑ i, X.θ (x' i) d.1 * Y.θ (y' i) d.2 :=
      externalTrace X.μ Y.μ _ x' y' hz _ _ (X.Q.adm d.1) (Y.Q.adm d.2) (A.adm _ _)
    dsimp only [σ, CharacterFamily.weighted]
    rw [LinearMap.sum_apply]
    simp only [one_smul, char]
    rw [hexp, map_sum, map_sum, Finset.sum_comm (s := Finset.univ (α := X.Q.I × Y.Q.I))]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold β x' y' productForm
    rw [chart_tensor, Distribution.tensor_apply_tensor, ← hx, ← hy,
      projected_factor V hpos.sArthur_eq_zero, projected_factor N hneg.sArthur_eq_zero,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine ⟨trace, ?_⟩
  intro U S T δ hreal hv
  let pull := Hecke.TestFunction.pullback (δ.trans β.symm).toHomeomorph
  choose χ heval using fun s => hreal (pull s)
  refine ⟨χ, fun s y => congrFun (heval s) y, ?_⟩
  intro s s'
  rw [Transfer.value, heval, hv, same_extension]
  exact trace s

end Langlands.Endoscopy.Tempered
