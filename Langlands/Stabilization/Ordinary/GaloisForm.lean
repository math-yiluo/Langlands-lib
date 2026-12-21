import Langlands.Stabilization.Ordinary.EllipticFiniteness
import Langlands.Stabilization.Ordinary.WeilPullback
import Langlands.ClassFieldTheory.Local.Galois
import Langlands.Weil.Representation.ContinuityProof
import Mathlib.Analysis.Matrix.Normed

/-! # Galois form of the ordinary elliptic index set -/

noncomputable section
open Langlands.Global Langlands.Stabilization.Geometric
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Ordinary
open scoped Topology

namespace Langlands.Endoscopy.Global.Setting

variable {F : Type} [Field F] [NumberField F] (S : Setting F)

/-- Use the absolute Galois groups as the global and local Weil-type groups,
retaining all geometric choices, including the embeddings of closures. -/
def galoisForm : Setting F where
  G := S.G
  twist := S.twist
  W := Field.absoluteGaloisGroup F
  projection := ContinuousMonoidHom.id _
  dense := denseRange_id
  Wv := fun v => Field.absoluteGaloisGroup (AtPlace F v)
  localProjection := fun _ => ContinuousMonoidHom.id _
  localDense := fun _ => denseRange_id
  localization := fun v => (S.G.localization v).closure.res
  commutes _ _ := rfl
  galoisL := S.galoisL
  dualModel := S.dualModel
  localDualModel := S.localDualModel

theorem galoisForm_isAdmissible (V : Finset (Place F)) :
    S.galoisForm.IsAdmissible V ↔ S.IsAdmissible V := Iff.rfl

/-- Pull a datum on the Galois form back to the given global setting. -/
def ofGalois (D : S.galoisForm.Datum) : S.Datum :=
  D.weilPullback S.projection S.localization S.localProjection S.commutes

variable (D E : S.galoisForm.Datum)

theorem ofGalois_dual : (S.ofGalois D).datum.dual = D.datum.dual :=
  D.weilPullback_dual S.projection S.localization S.localProjection S.commutes

theorem ofGalois_isElliptic : (S.ofGalois D).datum.IsElliptic ↔ D.datum.IsElliptic :=
  D.datum.isElliptic_weilPullback_iff S.dense

theorem ofGalois_equivalent :
    (S.ofGalois D).Equivalent (S.ofGalois E) ↔ D.Equivalent E :=
  D.equivalent_weilPullback_iff E S.projection S.localization S.localProjection S.commutes S.dense

/-- The outer automorphism groups are canonically isomorphic. -/
def ofGaloisOut : D.datum.Out ≃* (S.ofGalois D).datum.Out :=
  D.weilPullbackOut S.projection S.localization S.localProjection S.commutes S.dense

/-- Keep the realizing group, its Galois form and the chosen dual models. -/
def ofGaloisRealization (R : Realization D) : Realization (S.ofGalois D) where
  group := R.group
  quasiSplit := R.quasiSplit
  galoisGroup := R.galoisGroup
  connected := R.connected
  dual_eq := R.dual_eq.trans (S.ofGalois_dual D).symm
  outer x hx := by
    obtain ⟨g, hg, h, hh, he⟩ := R.outer (x.1, S.projection x.2) hx
    refine ⟨g, hg, h, ?_, ?_⟩
    · rwa [S.ofGalois_dual]
    · rw [S.ofGalois_dual]
      exact he
  dualModel := R.dualModel
  localDualModel := R.localDualModel

theorem ofGaloisRealization_isRelevant (R : Realization D) :
    (S.ofGaloisRealization D R).IsRelevant ↔ R.IsRelevant := by
  have hd : S.dual = S.galoisForm.dual :=
    S.dual_eq_galois.trans S.galoisForm.dual_eq_galois.symm
  constructor
  · rintro hr v
    obtain ⟨y', j, y, e, t, hy, hreg, hmatch⟩ := hr v
    obtain ⟨x, hx, he⟩ := e.admissible
    refine ⟨y', j, y, ⟨e.source, e.target, e.iso, x, hd ▸ hx, he⟩, t, hy, hreg, hmatch⟩
  · rintro hr v
    obtain ⟨y', j, y, e, t, hy, hreg, hmatch⟩ := hr v
    obtain ⟨x, hx, he⟩ := e.admissible
    refine ⟨y', j, y, ⟨e.source, e.target, e.iso, x, hd.symm ▸ hx, he⟩, t, hy, hreg, hmatch⟩

theorem ofGalois_isRelevant (h : S.galoisForm.IsRelevant D) : S.IsRelevant (S.ofGalois D) := by
  obtain ⟨E, hDE, R, hr⟩ := h
  exact ⟨S.ofGalois E, (S.ofGalois_equivalent D E).mpr hDE, S.ofGaloisRealization E R,
    (S.ofGaloisRealization_isRelevant E R).mpr hr⟩

theorem ofGalois_isUnramifiedAt {v : FinitePlace F} (h : S.galoisForm.IsUnramifiedAt D v) :
    S.IsUnramifiedAt (S.ofGalois D) v := by
  intro w hw
  obtain ⟨g, hg, he⟩ := h (S.localProjection (.inr v) w) hw
  refine ⟨g, ?_, ?_⟩
  · change (g, S.projection (S.localization (.inr v) w)) ∈ D.datum.group
    rw [S.commutes]
    exact hg
  · rw [S.ofGalois_dual]
    exact he

variable {V V' : Finset (Place F)}

theorem ofGalois_isEllipticOutside (h : S.galoisForm.IsEllipticOutside V D) :
    S.IsEllipticOutside V (S.ofGalois D) :=
  ⟨S.ofGalois_isRelevant D h.1, (S.ofGalois_isElliptic D).mpr h.2.1,
    fun v hv => S.ofGalois_isUnramifiedAt D (h.2.2 v hv)⟩

/-- The inclusion of elliptic classes coming from the Galois form. -/
def ofGaloisEellOutside (V : Finset (Place F)) : S.galoisForm.EellOutside V ↪ S.EellOutside V where
  toFun := Quotient.map' (Subtype.map S.ofGalois (S.ofGalois_isEllipticOutside (V := V)))
    (fun _ _ h => (S.ofGalois_equivalent _ _).mpr h)
  inj' := by
    intro a b h
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    have hab : Quotient.mk (S.setoid.comap
        (Subtype.val : {D : S.Datum // S.IsEllipticOutside V D} → S.Datum))
        (Subtype.map S.ofGalois (S.ofGalois_isEllipticOutside (V := V)) a) =
      Quotient.mk _ (Subtype.map S.ofGalois (S.ofGalois_isEllipticOutside (V := V)) b) := h
    exact Quotient.sound ((S.ofGalois_equivalent a.val b.val).mp (Quotient.exact hab))

theorem ofGaloisEellOutside_mk (h : S.galoisForm.IsEllipticOutside V D) :
    S.ofGaloisEellOutside V (ClassesWith.mk D h) =
      ClassesWith.mk (S.ofGalois D) (S.ofGalois_isEllipticOutside D h) := rfl

theorem ofGaloisEellOutside_enlarge (h : V ⊆ V') (a : S.galoisForm.EellOutside V) :
    S.ofGaloisEellOutside V' (EellOutside.enlarge h a) =
      EellOutside.enlarge h (S.ofGaloisEellOutside V a) := by
  induction a using Quotient.inductionOn with | h a => rfl

section Reflection

open scoped Matrix.Norms.Operator

/-- The matrix part of a continuous homomorphic section over the absolute
Galois group is locally constant. -/
theorem isLocallyConstant_matrix {K : Type} [Field K] {n : ℕ}
    (c : Field.absoluteGaloisGroup K →* ComplexGL n) (hc : Continuous c) :
    IsLocallyConstant c := by
  let := Langlands.LocalClassField.absoluteGaloisNonarchimedean K
  let f : Field.absoluteGaloisGroup K →* Matrix (Fin n) (Fin n) ℂ :=
    (Units.coeHom _).comp c
  have hf : Continuous f := Units.continuous_val.comp hc
  have hU : {σ | ‖f σ - 1‖ < (1/2 : ℝ)} ∈ 𝓝 (1 : Field.absoluteGaloisGroup K) := by
    apply (isOpen_lt (hf.sub continuous_const).norm continuous_const).mem_nhds
    simp
  obtain ⟨U, hU⟩ := NonarchimedeanGroup.is_nonarchimedean _ hU
  have hk : IsOpen (c.ker : Set (Field.absoluteGaloisGroup K)) := by
    apply c.ker.isOpen_of_openSubgroup (U := U)
    intro σ hσ
    exact Units.ext (Langlands.Weil.eq_one_of_small_submonoid (U.toSubmonoid.map f)
      (by rintro _ ⟨τ, hτ, rfl⟩; exact (hU hτ).le) _ ⟨σ, hσ, rfl⟩)
  refine IsLocallyConstant.iff_isOpen_fiber_apply.mpr fun σ => ?_
  have he : c ⁻¹' {c σ} = (fun τ => τ * σ⁻¹) ⁻¹' (c.ker : Set _) := by
    ext τ
    simp [MonoidHom.mem_ker, mul_inv_eq_one]
  rw [he]
  exact hk.preimage (continuous_id.mul continuous_const)

private theorem change_fiber {K : Type} [Group K] {n : ℕ}
    {H : Subgroup (ComplexGL n × K)} {c : K → ComplexGL n}
    (hc : ∀ σ, (c σ, σ) ∈ H) {σ τ : K} (he : c σ = c τ)
    {x : ComplexGL n} (hx : (x, σ) ∈ H) : (x, τ) ∈ H := by
  have h := H.mul_mem (H.mul_mem hx (H.inv_mem (hc σ))) (hc τ)
  simpa [he] using h

private theorem galois_section :
    ∃ c : Field.absoluteGaloisGroup F →* ComplexGL S.galoisL.n,
      IsLocallyConstant c ∧ ∀ σ, (c σ, σ) ∈ D.datum.group := by
  obtain ⟨s, hs, ht⟩ := D.datum.split
  refine ⟨(MonoidHom.fst _ _).comp s,
    isLocallyConstant_matrix (K := F) _ hs.fst, fun σ => ?_⟩
  change ((s σ).1, σ) ∈ D.datum.group
  rw [show ((s σ).1, σ) = s σ from Prod.ext rfl (ht σ).2.symm]
  exact (ht σ).1

/-- On data pulled back from the Galois form, density on inertia lets
the unramifiedness test detect every Galois inertia element. -/
theorem ofGalois_isUnramifiedOutside_iff (h : DenseInertiaOutside S V) :
    S.IsUnramifiedOutside (S.ofGalois D) V ↔ S.galoisForm.IsUnramifiedOutside D V := by
  refine ⟨fun hu v hv σ hσ => ?_, fun hu v hv => S.ofGalois_isUnramifiedAt D (hu v hv)⟩
  obtain ⟨c, hc, ht⟩ := S.galois_section D
  let r := (S.G.localization (.inr v)).closure.res
  have hcl := h v hv (show σ ∈ inertia v from hσ)
  obtain ⟨_, he, w, hw, rfl⟩ := mem_closure_iff.mp hcl _
    ((hc.isOpen_fiber (c (r σ))).preimage r.continuous) rfl
  obtain ⟨g, hg, hcomm⟩ := hu v hv w hw
  change (g, S.projection (S.localization (.inr v) w)) ∈ D.datum.group at hg
  rw [S.commutes] at hg
  rw [S.ofGalois_dual] at hcomm
  exact ⟨g, change_fiber ht (show c (r (S.localProjection (.inr v) w)) = c (r σ) from he)
    hg, hcomm⟩

/-- A realization of a pullback also realizes the original Galois datum.
The two locally constant matrix sections let us test the outer action on
the dense image of the global projection. -/
def toGaloisRealization (R : Realization (S.ofGalois D)) : Realization D where
  group := R.group
  quasiSplit := R.quasiSplit
  galoisGroup := R.galoisGroup
  connected := R.connected
  dual_eq := R.dual_eq.trans (S.ofGalois_dual D)
  outer x hx := by
    obtain ⟨c, hc, ht⟩ := S.galois_section D
    obtain ⟨d, hd, hu⟩ := R.dualModel.section_exists
    have hcd := hc.prodMk (isLocallyConstant_matrix (K := F) d hd)
    obtain ⟨_, he, w, rfl⟩ := mem_closure_iff.mp (S.dense x.2) _
      (hcd.isOpen_fiber (c x.2, d x.2)) rfl
    have ec : c (S.projection w) = c x.2 := congrArg Prod.fst he
    have ed : d (S.projection w) = d x.2 := congrArg Prod.snd he
    obtain ⟨g, hg, h, hh, e⟩ := R.outer (x.1, w) (change_fiber ht ec.symm hx)
    rw [S.ofGalois_dual] at hh e
    exact ⟨g, change_fiber hu ed hg, h, hh, e⟩
  dualModel := R.dualModel
  localDualModel := R.localDualModel

theorem toGaloisRealization_isRelevant (R : Realization (S.ofGalois D)) :
    (S.toGaloisRealization D R).IsRelevant ↔ R.IsRelevant :=
  (S.ofGaloisRealization_isRelevant D (S.toGaloisRealization D R)).symm

/-- Reflect relevance of a class when realizations can be transported
to equivalent representatives on the Weil side. -/
theorem ofGalois_isRelevant_iff (hT : S.RealizationTransportStatement) :
    S.IsRelevant (S.ofGalois D) ↔ S.galoisForm.IsRelevant D := by
  refine ⟨fun h => ?_, S.ofGalois_isRelevant D⟩
  obtain ⟨R, hr⟩ := (S.isRelevant_iff hT _).mp h
  exact ⟨D, S.galoisForm.setoid.iseqv.refl D, S.toGaloisRealization D R,
    (S.toGaloisRealization_isRelevant D R).mpr hr⟩

theorem ofGalois_isEllipticOutside_iff (hT : S.RealizationTransportStatement)
    (h : DenseInertiaOutside S V) :
    S.IsEllipticOutside V (S.ofGalois D) ↔ S.galoisForm.IsEllipticOutside V D :=
  and_congr (S.ofGalois_isRelevant_iff D hT) (and_congr (S.ofGalois_isElliptic D)
    (S.ofGalois_isUnramifiedOutside_iff D h))

end Reflection

end Langlands.Endoscopy.Global.Setting
