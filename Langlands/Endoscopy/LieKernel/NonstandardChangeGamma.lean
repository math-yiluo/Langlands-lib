import Langlands.Endoscopy.LieKernel.NonstandardChange
import Langlands.Endoscopy.LieKernel.Change
import Langlands.Endoscopy.LieKernel.WeilRootChange
import Langlands.Endoscopy.LieKernel.ChangeCartan
import Langlands.Endoscopy.LieKernel.ChangeAutomorphism
import Langlands.Endoscopy.LieKernel.ChangeMeasures
import Langlands.Endoscopy.LieKernel.WeilProof
import Langlands.Endoscopy.LieKernel.NonstandardChangeTriple
import Langlands.Endoscopy.LieKernel.NonstandardChangeSigns
import Langlands.Endoscopy.Nonstandard.TripleIdentificationProof

/-! # Equal changes of Weil index along a nonstandard triple -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.NonstandardChangeGamma

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis Nonstandard TransferFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

set_option backward.isDefEq.respectTransparency false

section Cartan

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- An automorphism commuting with the rational adjoint action preserves each Cartan. -/
theorem mem_cartan_map (hG : IsConnectedReductive G) (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) {x v : Space G}
    (hv : v ∈ Cartan G x) : τ v ∈ Cartan G x := by
  apply LinearMap.mem_ker.mpr
  rw [LieModule.toEnd_apply_apply, ← ChangeCartan.map_lie hG τ hτ]
  have hv' := LinearMap.mem_ker.mp hv
  rw [LieModule.toEnd_apply_apply] at hv'
  rw [hv', LinearEquiv.map_zero]

end Cartan

section Pair

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] {A B : DiagramPinned F K}
  {ψ ψ' : UnitaryAdditiveCharacter F}

/-- Two compatible Cartan identifications along the same linear map intertwine the two
changes of Fourier pairing. -/
theorem intertwine {P : Kernel A.group ψ} {Q : Kernel B.group ψ} {P' : Kernel A.group ψ'}
    {Q' : Kernel B.group ψ'} (hQ : Q.IsKernel)
    {τA : Space A.group ≃ₗ[F] Space A.group} {τB : Space B.group ≃ₗ[F] Space B.group}
    (relA : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τA w)))
    (relB : ∀ v w, ψ'.complex (Q'.pairing.form v w) = ψ.complex (Q.pairing.form v (τB w)))
    {x : Space A.group} {y : Space B.group} {e : Cartan A.group x ≃ₗ[F] Cartan B.group y}
    (hcomp : CompatibleAt P Q x y e) (hcomp' : CompatibleAt P' Q' x y e)
    (hτA : ∀ v ∈ Cartan A.group x, τA v ∈ Cartan A.group x)
    (hτB : ∀ v ∈ Cartan B.group y, τB v ∈ Cartan B.group y) (v : Cartan A.group x) :
    (e ⟨τA v.val, hτA _ v.property⟩).val = τB (e v).val := by
  obtain ⟨_, hy, _⟩ := hcomp.2
  have hnd := ChangeMeasures.cartanForm_nondegenerate Q (hQ.haar y hy)
  have h := ChangeAutomorphism.eq_of_character_pairing ψ hnd
    (u := e ⟨τA v.val, hτA _ v.property⟩) (u' := ⟨τB (e v).val, hτB _ (e v).property⟩)
    fun u => by
      obtain ⟨u0, rfl⟩ := e.surjective u
      change ψ.complex (Q.pairing.form (e u0).val (e ⟨_, hτA _ v.property⟩).val) =
        ψ.complex (Q.pairing.form (e u0).val (τB (e v).val))
      rw [hcomp.1, ← relB, hcomp'.1, relA]
  exact congrArg Subtype.val h

end Pair

section Gamma

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  [IsAlgClosure F K] {A B : DiagramPinned F K}

local notation "b" => algebraBaseMap F K

theorem self_mem_centralizer (z : A.lie) : z ∈ centralizerLie A z := by
  apply LinearMap.mem_ker.mpr
  rw [LieModule.toEnd_apply_apply]
  exact lie_self z

/-- An identification of centralizers carries the point to the point. -/
theorem identify_point {T : LeviTriple A B} {X : ToralPoint A.datum K} {z : A.lie} {w : B.lie}
    {e : centralizerLie A z ≃ₗ[F] centralizerLie B w} (he : T.IdentifiesCentralizers X z w e) :
    (e ⟨z, self_mem_centralizer z⟩).val = w := by
  obtain ⟨g, h, hgz, hhw, hdir⟩ := he
  obtain ⟨U, hU, hU'⟩ := hdir ⟨z, self_mem_centralizer z⟩
  rw [IdentifiedCentralizersProof.atTorus_unique hU hgz] at hU'
  exact IdentifiedCentralizersProof.rational_unique hU' hhw

theorem isSplitTorus_chart {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {x : Space G} (C : LieTrace.RegularChart x) :
    IsSplitTorus ((CommGroupScheme.baseChange b).obj C.T).toGrp :=
  AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure C.T C.maximal.1

theorem gamma_algebra {pγ qγ p'γ q'γ cA cA' cB cB' SA SB : ℂ}
    (hA : p'γ * cA = pγ * cA' * SA) (hB : q'γ * cB = qγ * cB' * SB) (h1 : cB = cA)
    (h2 : cB' = cA') (h3 : SB = SA) (h0 : cA ≠ 0) : p'γ * qγ = pγ * q'γ := by
  subst h1 h2 h3
  apply mul_right_cancel₀ h0
  linear_combination qγ * hA - pγ * hB

set_option maxHeartbeats 2000000 in
/-- At one corresponding pair, the single-group changes of Weil index of the two kernels
agree. -/
theorem gamma_change (hW : WeilRootChangeStatement.{0}) (hK : KernelChangeStatement.{0})
    (T : LeviTriple A B) {ψ ψ' : UnitaryAdditiveCharacter F}
    {P : Kernel A.group ψ} {Q : Kernel B.group ψ} {P' : Kernel A.group ψ'}
    {Q' : Kernel B.group ψ'} (hc : NonstandardCompatible T P Q)
    (hc' : NonstandardCompatible T P' Q') {z : A.lie} {w : B.lie} (hzw : T.Corresponds z w) :
    P'.gamma * Q.gamma = P.gamma * Q'.gamma := by
  obtain ⟨X, hX, hzX, hwX⟩ := hzw
  obtain ⟨e, hide, hcomp⟩ := hc.2.2 X hX z hzX w hwX
  obtain ⟨e', hide', hcomp'⟩ := hc'.2.2 X hX z hzX w hwX
  obtain rfl := identifiesCentralizersUnique T X hX z w e e' hide hide'
  obtain ⟨hz, hw, -⟩ := hcomp.2
  have hGA := hc.1.reductive
  have hGB := hc.2.1.reductive
  obtain ⟨τA, relA⟩ := (hK A.group ψ ψ' P P' hc.1 hc'.1).1.exists
  obtain ⟨τB, relB⟩ := (hK B.group ψ ψ' Q Q' hc.2.1 hc'.2.1).1.exists
  have eqA := ((hK A.group ψ ψ' P P' hc.1 hc'.1).2 τA relA).1
  have eqB := ((hK B.group ψ ψ' Q Q' hc.2.1 hc'.2.1).2 τB relB).1
  have hτA : ∀ v ∈ Cartan A.group z, τA v ∈ Cartan A.group z :=
    fun v hv => mem_cartan_map hGA τA eqA hv
  have hτB : ∀ v ∈ Cartan B.group w, τB v ∈ Cartan B.group w :=
    fun v hv => mem_cartan_map hGB τB eqB hv
  have hez : (e ⟨z, self_mem_centralizer z⟩).val = w := identify_point hide
  have hint : (e ⟨τA z, hτA z (self_mem_centralizer z)⟩).val = τB w :=
    (intertwine hc.2.1 relA relB hcomp hcomp' hτA hτB ⟨z, self_mem_centralizer z⟩).trans
      (congrArg τB hez)
  obtain ⟨⟨CA⟩, hCA⟩ := hW (K := K) A.group hGA ψ ψ' P P' τA relA z hz
  obtain ⟨⟨CB⟩, hCB⟩ := hW (K := K) B.group hGB ψ ψ' Q Q' τB relB w hw
  obtain ⟨tA', aA, aA', htA', hadA, hadA', hvA, hnA, -, heqA⟩ := hCA CA
  obtain ⟨tB', aB, aB', htB', hadB, hadB', hvB, -, -, heqB⟩ := hCB CB
  -- the Cartan indices agree
  have := ChangeMeasures.isModuleTopology_cartan (G := A.group) z
  have := ChangeMeasures.isModuleTopology_cartan (G := B.group) w
  have hcI := WeilProof.weilIndex_halfPhase_linearEquiv ψ ψ (ChangeMeasures.cartanForm P z)
    (ChangeMeasures.cartanForm_isSymm Q w)
    (ChangeMeasures.cartanForm_nondegenerate Q (hc.2.1.haar w hw)) e
    (fun v => by
      exact congrArg (fun t => ψ.complex (t / 2)) (hcomp.1 v v))
  have hcI' := WeilProof.weilIndex_halfPhase_linearEquiv ψ' ψ' (ChangeMeasures.cartanForm P' z)
    (ChangeMeasures.cartanForm_isSymm Q' w)
    (ChangeMeasures.cartanForm_nondegenerate Q' (hc'.2.1.haar w hw)) e
    (fun v => by
      exact congrArg (fun t => ψ'.complex (t / 2)) (hcomp'.1 v v))
  -- the sign products agree
  have hTA := isSplitTorus_chart (K := K) CA
  have hTB := isSplitTorus_chart (K := K) CB
  obtain ⟨φ, hφσ, hφneg, c, hc0, hcv⟩ :=
    NonstandardChangeTriple.exists_triple_root_equiv T hGA hGB CA CB hTA hTB hX hide
  have hRA := rootFinset_isGaloisRootSet (K := K) hGA CA.maximal hTA
  have hRB := rootFinset_isGaloisRootSet (K := K) hGB CB.maximal hTB
  have key : ∀ (V V' : A.lie) (hV : V ∈ centralizerLie A z) (hV' : V' ∈ centralizerLie A z),
      V = V' → (e ⟨V, hV⟩).val = (e ⟨V', hV'⟩).val := by
    rintro V V' hV hV' rfl
    rfl
  have hrel0 : Additive.ofMul (Lie.targetMap CB.i F CB.t) =
      (e ⟨_, NonstandardChangeCharts.chart_mem_centralizer CA CA.t⟩).val :=
    (NonstandardChangeCharts.chart_point_eq CB).trans
      (hez.symm.trans (key _ _ _ _ (NonstandardChangeCharts.chart_point_eq CA).symm))
  have hrel1 : Additive.ofMul (Lie.targetMap CB.i F tB') =
      (e ⟨_, NonstandardChangeCharts.chart_mem_centralizer CA tA'⟩).val :=
    (congrArg Additive.ofMul htB').trans (hint.symm.trans (key _ _ _ _
      (congrArg Additive.ofMul htA').symm))
  have hS := NonstandardChangeSigns.prod_sign_eq hRA.galois_mem hRB.galois_mem hRB.neg_mem φ
    hφσ hφneg (fun α => aA' α / aA α) (fun β => aB' β / aB β)
    (fun σ α hα => by
      simp only [Units.val_div_eq_div_val]
      rw [hadA.galois σ α hα, hadA'.galois σ α hα, map_div₀])
    (fun β hβ => by
      apply Units.ext
      simp only [Units.val_div_eq_div_val]
      have h1 := (hvB β hβ).1
      have h2 := (hvB β hβ).2
      have h3 := (hvA _ (φ ⟨β, hβ⟩).property).1
      have h4 := (hvA _ (φ ⟨β, hβ⟩).property).2
      have h5 := hcv CA.t CB.t hrel0 ⟨β, hβ⟩
      have h6 := hcv tA' tB' hrel1 ⟨β, hβ⟩
      change (aB' β : K) = NonstandardChangeRoots.chartValue K tB' β at h2
      change (aB β : K) = NonstandardChangeRoots.chartValue K CB.t β at h1
      change (aA (φ ⟨β, hβ⟩).val : K) =
        NonstandardChangeRoots.chartValue K CA.t (φ ⟨β, hβ⟩).val at h3
      change (aA' (φ ⟨β, hβ⟩).val : K) =
        NonstandardChangeRoots.chartValue K tA' (φ ⟨β, hβ⟩).val at h4
      rw [h1, h2, h3, h4, h5, h6, mul_div_mul_left _ _ (hc0 _)])
  -- assemble
  have hn0 : Theta.weilIndex (fun v : Cartan A.group z =>
      ψ.complex (P.pairing.form v.val v.val / 2)) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnA
    exact zero_ne_one hnA
  exact gamma_algebra heqA heqB hcI hcI' hS hn0

end Gamma

end Langlands.Endoscopy.LieKernel.NonstandardChangeGamma
