import Langlands.Stabilization.Geometric.Descent.RepresentativeRatios
import Langlands.Stabilization.Geometric.OrbitalRatioTranslateProof
import Langlands.Stabilization.Geometric.LeviMeasuredPlaces

/-! # Normalizing the orbital rows of the Levi epsilon products -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula MeasureTheory
open scoped Classical CategoryTheory.MonObj

universe u w

namespace Langlands.Stabilization.Geometric

open GeometricTests OrbitalLift
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_locallyCompact
  GlobalCentralTorus.domain_secondCountable

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {B : DistributionBasis ζ V T} {c : ζ.OrbitalClass V}
    {j k : M.Indices V} {x : W.domain V j} {y : W.domain V k}

namespace DistributionBasis

/-- The chosen orbital basis element is represented up to a nonzero
multiple by an integral on one lift of its class. -/
def HasOrbitalIntegral (B : DistributionBasis ζ V T) (c : ζ.OrbitalClass V) : Prop :=
  ∃ (j : M.Indices V) (x : W.domain V j) (m : QuotientMeasure x) (a : ℂˣ),
    B.OrbitalRatio c m a

theorem OrbitalRatio.conjugate {m : QuotientMeasure x} {a : ℂˣ}
    (h : B.OrbitalRatio c m a) (g : W.domain V j) :
    B.OrbitalRatio c (m.move g) a := by
  refine ⟨?_, fun f => (m.move_integrable g _).mpr (h.integrable f),
    fun f => (m.move_eval g _).trans (h.value_eq f)⟩
  apply W.orbit_eq_of_point (x := ⟨j, (twistedConj (MonoidHom.id _) g x).val⟩)
  rw [← h.represents]
  refine ⟨1, g⁻¹, congrArg (Sigma.mk j) ?_⟩
  rw [map_one, one_mul, twistedConj_apply, MulAut.conj_apply]
  change _ = (g⁻¹ * x * (g⁻¹)⁻¹).val
  rw [inv_inv]
  rfl

/-- Transport to another point of the class, keeping the exact factor
from the central translation. -/
theorem OrbitalRatio.at_lift {m : QuotientMeasure x} {a : ℂˣ}
    (h : B.OrbitalRatio c m a) (z : W.Points V) (g : W.domain V j)
    (e : (⟨k, y.val⟩ : M.Points V) =
      ⟨j, W.embedAt V j z * MulAut.conj g.val x.val⟩) :
    ∃ n : QuotientMeasure y, B.OrbitalRatio c n ((ζ.onPlaces V z)⁻¹ * a) := by
  obtain rfl : k = j := congrArg Sigma.fst e
  let t : W.domain V k := ⟨W.embedAt V k z, T.center_mem k z⟩
  have hy : y = t * twistedConj (MonoidHom.id _) g⁻¹ x := by
    apply Subtype.ext
    rw [twistedConj_apply, inv_inv]
    exact eq_of_heq (Sigma.mk.inj e).2
  subst y
  obtain ⟨n, _, _, hn⟩ := orbitalRatioTranslate T (m.move g⁻¹) z
  exact ⟨n, (hn B c a).mp (h.conjugate g⁻¹)⟩

namespace HasOrbitalIntegral

variable (h : B.HasOrbitalIntegral c) (hy : (⟨k, y.val⟩ : M.Points V) ∈ c.val)
    (n : QuotientMeasure y)

include h hy in
theorem existsUnique : ∃! a : ℂˣ, B.OrbitalRatio c n a := by
  obtain ⟨j, x, m, a, ha⟩ := h
  rw [← ha.represents] at hy
  obtain ⟨z, g, e⟩ := hy
  obtain ⟨n', hn'⟩ := ha.at_lift z g e
  obtain ⟨b, hb⟩ := Descent.RepresentativeRatios.rescale hn' n
  exact ⟨b, hb, fun _ h' => h'.unique hb⟩

def ratio (h : B.HasOrbitalIntegral c) (hy : (⟨k, y.val⟩ : M.Points V) ∈ c.val)
    (n : QuotientMeasure y) : ℂˣ :=
  (h.existsUnique hy n).exists.choose

theorem spec : B.OrbitalRatio c n (h.ratio hy n) :=
  (h.existsUnique hy n).exists.choose_spec

end HasOrbitalIntegral
end DistributionBasis

namespace LeviMeasuredPlaces

variable {K : ArchCompact W V} (D : LeviMeasuredPlaces.{u,w} ζ K)
    (q : ∀ i, (D.places.tests i).Index) (hq : D.tuple q ∈ W.domain V (D.components q))
    (h : B.HasOrbitalIntegral c) (hc : (⟨D.components q, D.tuple q⟩ : M.Points V) ∈ c.val)

/-- The ratio of the product of the given local measures to the orbital
basis element, determined by one normalization anywhere in the class. -/
def productRatio (hq : D.tuple q ∈ W.domain V (D.components q))
    (h : B.HasOrbitalIntegral c) (hc : (⟨D.components q, D.tuple q⟩ : M.Points V) ∈ c.val) :
    ℂˣ :=
  h.ratio (y := D.lift q hq) hc (productMeasure T.arch _ (D.measures q hq))

variable {G : GlobalKGroup F} (l : GlobalLeviEmbedding M G) (s : Finset V)

theorem coordinate (f : D.places.functions l s) (hf : f.val ∘ forgetHeight W V ∈ T.space) :
    (D.productRatio q hq h hc : ℂ)⁻¹ * D.places.regular l s f q =
      B.invariant (B.orbital c) ⟨_, hf⟩ := by
  rw [← D.invariant q hq l s
    (h.spec (y := D.lift q hq) hc (productMeasure T.arch _ (D.measures q hq))) f hf]
  exact inv_mul_cancel_left₀ (Units.ne_zero (D.productRatio q hq h hc)) _

/-- Two local tuples with the same global class give the same normalized
answer, even for different representatives agreeing only on the height domain. -/
theorem coordinate_eq (p : ∀ i, (D.places.tests i).Index)
    (hp : D.tuple p ∈ W.domain V (D.components p))
    (hd : (⟨D.components p, D.tuple p⟩ : M.Points V) ∈ c.val)
    (f g : D.places.functions l s) (hf : f.val ∘ forgetHeight W V ∈ T.space)
    (e : f.val ∘ forgetHeight W V = g.val ∘ forgetHeight W V) :
    (D.productRatio q hq h hc : ℂ)⁻¹ * D.places.regular l s f q =
      (D.productRatio p hp h hd : ℂ)⁻¹ * D.places.regular l s g p := by
  have hg : g.val ∘ forgetHeight W V ∈ T.space := e ▸ hf
  rw [D.coordinate q hq h hc l s f hf, D.coordinate p hp h hd l s g hg]
  exact congrArg (B.invariant (B.orbital c)) (Subtype.ext e)

end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric
