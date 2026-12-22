import Langlands.Endoscopy.Weighted.ToralStabilizer
import Langlands.Endoscopy.Weighted.GeometricLieProof

/-! # Rational classes under simultaneous diagonalization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard Langlands.Ngo.Nonstandard StableOrbit MulAction
open scoped CategoryTheory.MonObj GeometricLie RationalLie ValuativeRel

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S}
local notation "K" => SeparableClosure F
variable {x y x' y' : RationalLie.Space C.M} {X Y : ToralPoint D (SeparableClosure F)}
    {m m' : Points (SeparableClosure F) C.M}

namespace LocalLevi

theorem Diagonalizes.move (hx : C.Diagonalizes x X m) (hx' : C.Diagonalizes x' X m') :
    (m'⁻¹ * m) • (extend K C.M x).val = (extend K C.M x').val := by
  rw [mul_smul, inv_smul_eq_iff]
  exact (diagonalizes_iff.mp hx).trans (diagonalizes_iff.mp hx').symm

theorem Diagonalizes.transport (hx : C.Diagonalizes x X m) {g : Points K C.M}
    (hg : g • (extend K C.M x).val = (extend K C.M x').val) :
    C.Diagonalizes x' X (m * g⁻¹) := by
  apply diagonalizes_iff.mpr
  change (m * g⁻¹) • (extend K C.M x').val = _
  rw [← hg, mul_smul, inv_smul_smul]
  exact diagonalizes_iff.mp hx

namespace JointDiagonalization

theorem symm (h : C.JointDiagonalization X Y x y) : C.JointDiagonalization Y X y x := by
  obtain ⟨a, b, g, hg, hg'⟩ := h
  exact ⟨b, a, g, hg', hg⟩

theorem smul (h : C.JointDiagonalization X Y x y) (n : rationalPoints C.M) :
    C.JointDiagonalization X Y (n • x) (n • y) := by
  obtain ⟨a, b, m, hx, hy⟩ := h
  exact ⟨a, b, _, hx.transport (extend_smul K C.M n x).symm,
    hy.transport (extend_smul K C.M n y).symm⟩

theorem unique (h : C.JointDiagonalization X Y x y) (h' : C.JointDiagonalization X Y x y') :
    y = y' := by
  have he := h.isotropy_eq
  obtain ⟨-, -, m, hx, hy⟩ := h
  obtain ⟨-, -, m', hx', hy'⟩ := h'
  have hg : m'⁻¹ * m ∈ isotropy (Points K C.M) (extend K C.M y) :=
    he ▸ show m'⁻¹ * m ∈ isotropy (Points K C.M) (extend K C.M x) from hx.move hx'
  apply (fixedEquiv K C.M).injective
  apply Subtype.ext
  exact (Eq.symm (show (m'⁻¹ * m) • (extend K C.M y).val = _ from hg)).trans (hy.move hy')

/-- Rationality of a geometric translate of one vector implies rationality
of the same translate of its partner. -/
theorem translate (h : C.JointDiagonalization X Y x y) {g : Points K C.M}
    (hg : g • (extend K C.M x).val = (extend K C.M x').val) :
    ∃ z, C.JointDiagonalization X Y x' z ∧
      g • (extend K C.M y).val = (extend K C.M z).val := by
  let t : Transporter (Points K C.M) (extend K C.M x) :=
    ⟨g, hg.symm ▸ (extend K C.M x').property⟩
  have hf : g • (extend K C.M y).val ∈ fixedPoints Gal(K/F) (Additive (lieKernel C.M K)) := by
    intro σ
    have hc : g⁻¹ * (σ • g) ∈ isotropy (Points K C.M) (extend K C.M y) := by
      rw [← h.isotropy_eq]
      exact ((transporterCocycle _ _ t).val σ).property
    change (g⁻¹ * (σ • g)) • (extend K C.M y).val = (extend K C.M y).val at hc
    rw [mul_smul, inv_smul_eq_iff] at hc
    rw [smul_distrib_smul, (extend K C.M y).property σ]
    exact hc
  let t' : Transporter (Points K C.M) (extend K C.M y) := ⟨g,hf⟩
  have he : g • (extend K C.M y).val = (extend K C.M (endpoint K C.M y t')).val :=
    (extend_endpoint K C.M y t').symm
  obtain ⟨a, b, m, hx, hy⟩ := h
  exact ⟨_, ⟨a, b, _, hx.transport hg, hy.transport he⟩, he⟩

theorem exists_partner (h : C.JointDiagonalization X Y x y) (hx' : C.Diagonalizes x' X m') :
    ∃ z, C.JointDiagonalization X Y x' z := by
  obtain ⟨m, hx, -⟩ := h.2.2
  obtain ⟨z, hz, -⟩ := h.translate (hx.move hx')
  exact ⟨z, hz⟩

end JointDiagonalization
end LocalLevi

namespace LocalLieFamily
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
  {b b' : RegularParameter π ρ S}

theorem base_diagonalizes (hb : toralOrbit S X = b.val) : ∃ m, C.Diagonalizes (U.y b) X m := by
  obtain ⟨z, hz, -, _, -, -, -, -, g, hg, -⟩ := U.represents b X hb
  exact ⟨g, z.ξ, hz ▸ z.tangent, hg⟩

theorem class_of_diagonalizes (hb : toralOrbit S X = b.val) (hx : C.Diagonalizes x X m) :
    ∃ c : LeviClasses (U.y b), ∃ n : rationalPoints C.M, U.leviPoint b c = n • x := by
  obtain ⟨a, ha⟩ := U.base_diagonalizes hb
  have he := ha.move hx
  let t : Transporter (Points K C.M) (extend K C.M (U.y b)) :=
    ⟨m⁻¹ * a, he.symm ▸ (extend K C.M x).property⟩
  have ht : endpoint K C.M (U.y b) t = x := by
    apply (fixedEquiv K C.M).injective
    apply Subtype.ext
    exact (extend_endpoint K C.M (U.y b) t).trans he
  let c := rationalClass _ _ t
  obtain ⟨n, hn⟩ := (rationalClass_eq_iff K C.M (U.y b) ((U.orbit b).A.repr c) t).mp
    ((U.orbit b).A.class_repr c)
  exact ⟨c, n, by rw [← ht]; exact hn.symm⟩

theorem class_eq_of_smul {c d : LeviClasses (U.y b)} {n : rationalPoints C.M}
    (h : n • U.leviPoint b d = U.leviPoint b c) : c = d := by
  let A := (U.orbit b).A
  exact (A.class_repr c).symm.trans (((rationalClass_eq_iff K C.M (U.y b)
    (A.repr c) (A.repr d)).mpr ⟨n,h⟩).trans (A.class_repr d))

/-- Simultaneous diagonalization after changing the second representative
by a rational Levi element. -/
def ClassMatch (U : LocalLieFamily C e) (b b' : RegularParameter π ρ S)
    (X Y : ToralPoint D K) (c : LeviClasses (U.y b)) (d : LeviClasses (U.y b')) : Prop :=
  ∃ z, C.JointDiagonalization X Y (U.leviPoint b c) z ∧
    ∃ n : rationalPoints C.M, U.leviPoint b' d = n • z

variable {U} {c : LeviClasses (U.y b)} {d d' : LeviClasses (U.y b')}

theorem ClassMatch.symm (h : U.ClassMatch b b' X Y c d) : U.ClassMatch b' b Y X d c := by
  obtain ⟨z, hz, n, hn⟩ := h
  exact ⟨_, hn.symm ▸ (hz.smul n).symm, n⁻¹, (inv_smul_smul n _).symm⟩

theorem ClassMatch.unique (h : U.ClassMatch b b' X Y c d) (h' : U.ClassMatch b b' X Y c d') :
    d = d' := by
  obtain ⟨z, hz, n, hn⟩ := h
  obtain ⟨z', hz', n', hn'⟩ := h'
  apply U.class_eq_of_smul (n := n * n'⁻¹)
  rw [hn, hn', mul_smul, inv_smul_smul, hz.unique hz']

variable (U)

theorem exists_classMatch (hb : toralOrbit S X = b.val) (hb' : toralOrbit S Y = b'.val)
    (h : C.JointDiagonalization X Y x y) (c : LeviClasses (U.y b)) :
    ∃ d, U.ClassMatch b b' X Y c d := by
  obtain ⟨m, hm⟩ := U.diagonalizes b c hb
  obtain ⟨z, hz⟩ := h.exists_partner hm
  obtain ⟨a, -, ha⟩ := hz.2.2
  obtain ⟨d, hd⟩ := U.class_of_diagonalizes hb' ha
  exact ⟨d, z, hz, hd⟩

theorem exists_classEquiv (hb : toralOrbit S X = b.val) (hb' : toralOrbit S Y = b'.val)
    (h : C.JointDiagonalization X Y x y) :
    ∃ q : LeviClasses (U.y b) ≃ LeviClasses (U.y b'),
      ∀ c d, q c = d ↔ U.ClassMatch b b' X Y c d := by
  choose f hf using U.exists_classMatch hb hb' h
  choose g hg using U.exists_classMatch hb' hb h.symm
  let q : LeviClasses (U.y b) ≃ LeviClasses (U.y b') :=
    ⟨f, g, fun c => (hg _).unique (hf c).symm, fun d => (hf _).unique (hg d).symm⟩
  refine ⟨q, fun c d => ⟨?_, fun hd => (hf c).unique hd⟩⟩
  rintro rfl
  exact hf c

end LocalLieFamily
end Langlands.Endoscopy.Weighted
