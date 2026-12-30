import Langlands.Stabilization.Descent.DescentReverse
import Langlands.Stabilization.Descent.DescentFirstProof
import Langlands.Stabilization.Descent.DescentSecondComponentProof

/-! # Comparing the three coordinates of a lifted triple -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open TwistedElliptic Endoscopy.LocalDuality Endoscopy.TwistedConjugacy

universe u v

namespace DescentReverse

variable {Γ S H : Type u} [Group Γ] [TopologicalSpace Γ] [Group S] [Group H]
  [MulDistribMulAction Γ S] [MulDistribMulAction Γ H] {E : CoeffComplex Γ}
  {P : DescentCover E S H}

private theorem inverse_pair {z : E.C} {y : S} {t : E.cycles}
    (ht : P.IsPair z 1 y 1 t) : P.IsPair 1 z⁻¹ 1 y⁻¹ t := by
  refine ⟨ht.1, by simp [ht.2.1], fun σ => ?_⟩
  have hc := P.centralB (show P.b (t.val.2.1 σ) ∈ P.b.range from ⟨_, rfl⟩)
  calc
    _ = y⁻¹ * P.b (t.val.2.1 σ) * y := by
      rw [Subgroup.mem_center_iff.mp hc, inv_mul_cancel_right]
    _ = _ := by
      rw [ht.2.2]
      simp only [smul_one, smul_inv']
      group

private theorem inverse_factor {z : E.C} {y : S} {f : H}
    (hf : P.c z * P.π y = f) : P.c 1 * P.π 1 = P.c z⁻¹ * P.π y⁻¹ * f := by
  have hc := P.centralC (show P.c z ∈ P.c.range from ⟨_, rfl⟩)
  rw [← hf, map_one, map_one, map_inv, map_inv,
    ← Subgroup.mem_center_iff.mp hc (P.π y), ← mul_inv_rev, inv_mul_cancel, one_mul]

variable [Subsingleton E.A] {V : Type u} {A : DescentAdelic P V}

private theorem compare_second (a : A.Choice)
    (f : ∀ v, fixedGroup (A.place v).Λ (A.place v).H)
    (q : A.Q₂) (g : fixedGroup Γ H) (h : ∀ v, fixedGroup (A.place v).Λ (A.place v).T)
    (hf : A.Represents f q)
    (ha : ∀ v, (a.g v).val = (f v).val * (A.place v).Q.π (h v).val * (A.place v).base g.val) :
    a.second = q := by
  obtain ⟨d, hd, hl⟩ := hf
  choose z y t hfac ht he using hl
  let b : A.Choice := {
    z := 1
    y := 1
    w := fun v => (z v)⁻¹
    i := fun v => (y v)⁻¹
    k := fun _ => 1
    g := f
    r := t
    factor := fun v => by
      rw [map_one (A.place v).L.c, map_one (A.place v).L.sc, mul_one]
      exact inverse_factor (hfac v)
    pair := fun v => by
      rw [map_one, map_one, mul_one]
      exact inverse_pair (ht v)
    central := fun v σ => by simp [boundary]
    integral := by
      filter_upwards [d.2] with v hv
      rw [← he v]
      exact hv
  }
  have hb : b.value = d := by
    apply RestrictedProduct.ext
    intro v
    exact (he v).symm
  calc
    a.second = b.second := (descentSecondComponent Γ E S H P V A).1 a b g h ha
    _ = q := by rw [DescentAdelic.Choice.second, hb, hd]

private theorem factor_cancel (a : A.Choice) (J Y : H) (g : fixedGroup Γ H)
    (hy : P.c a.z * P.π a.y = J * Y * g.val)
    (v : V) (i k f h : (A.place v).H)
    (hY : (A.place v).base Y = i * k * f * h)
    (hw : (A.place v).Q.c (a.w v) * (A.place v).Q.π (a.i v * a.k v) =
      (A.place v).base J * i * k) :
    (a.g v).val = f * h * (A.place v).base g.val := by
  apply mul_left_cancel (a := (A.place v).Q.c (a.w v) * (A.place v).Q.π (a.i v * a.k v))
  rw [← a.factor, ← (A.place v).center, ← (A.place v).cover, ← map_mul, hy,
    map_mul, map_mul, hY, hw]
  simp only [mul_assoc]

end DescentReverse

open GroupScheme Endoscopy.StableOrbit DescentDiagonal DescentInclusion DescentFirst
open scoped TwistedElliptic.Adelic

namespace DescentReverse

set_option maxHeartbeats 600000 in
private theorem compare_lifts (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I H S : Type u) [Group I] [Group H]
    [Group S] [MulDistribMulAction (Gal F) I] [MulDistribMulAction (Gal F) H]
    [MulDistribMulAction (Gal F) S] (D : DescentInclusion (Gal F) I H)
    (π : Geom G →* I) (e : TorusPoints T →* Points G)
    (E : CoeffComplex (Gal F)) [Subsingleton E.A] (P : DescentCover E S H)
    (V : Type u) (A : DescentAdelic P V) (L : V → Place e)
    (k : ∀ v, (A.place v).H) (a : A.Choice) (u₁ q₁ : Adelic.First T) (q₂ : A.Q₂) :
    (∀ (σ : Gal F) a, π (σ • a) = σ • π a) → (Subgroup.center I).comap π ≤ Subgroup.center (Geom G) →
    Function.Injective e → (∀ (σ : Gal F) a, e (σ • a) = σ • e a) →
    DescentDiagonal.center G ≤ Subgroup.center (Points G) →
    DescentDiagonal.center G ≤ (Adelic.diagonal T.toGrp).range.map e →
    Function.Injective (fun t v => (L v).restrict t) →
    Lifts D π e L k a u₁ q₁ q₂ → u₁ = q₁ ∧ a.second = q₂ := by
  intro hπ hc he heq hZ hT hinj hl
  obtain ⟨m, α, β, Y, j, ζ, g, f, h, i, hm, hY, hζ, hy, hz,
    ⟨b, hb, hbc, hq₁⟩, ⟨t, ht, htloc⟩, hf, hv⟩ := hl
  rw [hy] at hz
  obtain ⟨_, _, _, b', hb', hbc', hproj⟩ :=
    descentFirst.{u,u} F G T I H D π e m α β Y j ζ g hπ hc he heq hZ hT hm hY hζ hz
  have h₁ : u₁ = q₁ := by
    have heq' : b' = b := Subtype.ext (funext fun σ => (hb' σ).trans (hb σ).symm)
    subst b'
    exact ht.symm.trans ((hproj V L hinj t htloc).trans hq₁)
  have h₂ : a.second = q₂ := by
    apply compare_second _ f _ g h hf
    intro v
    exact factor_cancel _ _ _ _ hy v _ _ _ _ (hv v).1 (hv v).2
  exact ⟨h₁, h₂⟩

private theorem cover_kernel {B₁ B₂ B₃ U Q : Type u} [CommGroup B₁]
    [CommGroup B₂] [CommGroup B₃] [CommGroup U] [CommGroup Q]
    (R : DescentDiagram B₁ B₂ B₃) {X : Type v} (cls : X → U)
    (triple : X → B₁ × B₂ × B₃) (qInf : U →* R.Infinity) (q₀ : R.Infinity →* Q)
    (hq : ∀ x, qInf (cls x) = R.project (triple x))
    (h : ∀ q, R.project q ∈ q₀.ker → ∃ x, triple x = q) : q₀.ker ≤ qInf.range := by
  intro x hx
  obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective R.relations.range x
  obtain ⟨r, hr⟩ := h q hx
  exact ⟨cls r, (hq r).trans (congrArg R.project hr)⟩

end DescentReverse

open DescentReverse

set_option maxHeartbeats 600000 in
/-- Identify the second component from local pairs and recover each kernel class
from the prescribed compatible lifts of its three coordinates. -/
theorem descentReverse : DescentReverseStatement.{u,v} := by
  refine ⟨?_, ?_⟩
  · intro Γ _ _ E _ S H _ _ _ _ P V A
    exact compare_second
  intro F _ _ G _ _ T I H S _ _ _ _ _ _ D π e E _ P V A L K W _ κ U Q _ _
    C compact R qInf q₀ hπ hc he heq hZ hT hinj hq h₃ hlift
  refine cover_kernel R C.cls C.triple qInf q₀ hq ?_
  intro q hx
  obtain ⟨k, r, hk, hr, hl⟩ := hlift q hx
  have h12 := compare_lifts F G T I H S D π e E P V A L (fun v => (k v).val)
    (C.lifts r) (C.first r) q.1 q.2.1 hπ hc he heq hZ hT hinj hl
  have h₃' : C.third r = q.2.2 := by
    funext v
    rw [h₃, hr, hk]
  exact ⟨r, Prod.ext h12.1 (Prod.ext h12.2 h₃')⟩

end Langlands.Stabilization.Descent
