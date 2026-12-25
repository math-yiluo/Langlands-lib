import Langlands.Endoscopy.Weighted.GeometricTwistCentralizer
import Langlands.Endoscopy.Weighted.DescentParametrizationProof
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Basic

/-! # Proof of the geometric centralizers of the pairs in the descent family

Proof of `GeometricTwistCentralizerStatement`, the group argument for the
connected centralizer in the fibre count of Waldspurger, *A propos du lemme
fondamental pondéré tordu*, §5.4, pp. 152–153. Conjugation in the twisted
space is right conjugation `B.conj g p = g⁻¹ p g`. For a pair `(y, Z)` with
`y⁻¹ • Z = n • Z₀`, the point `exp(Z) · yηy⁻¹` is the conjugate of
`exp(Z₀) · η` by `(yn)⁻¹`, so all the subgroups involved are the conjugates by
`yn` of the corresponding subgroups at the base point. Uniqueness holds
because a divisible subgroup lies in every subgroup of finite index of a
subgroup containing it. -/

namespace Langlands.Endoscopy.Weighted

universe u v w l

section Group

variable {G : Type u} [Group G]

/-- Membership in the conjugate `y H y⁻¹`. -/
theorem geometricTwist_mem_map_conj_iff {H : Subgroup G} {y x : G} :
    x ∈ H.map (MulAut.conj y).toMonoidHom ↔ y⁻¹ * x * y ∈ H := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

/-- The image of a divisible subgroup under a homomorphism is divisible. -/
theorem HasAllRoots.map {G' : Type*} [Group G'] {A : Subgroup G} (hA : HasAllRoots A)
    (f : G →* G') : HasAllRoots (A.map f) := by
  rintro m hm _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hA m hm x hx
  exact ⟨f z, Subgroup.mem_map_of_mem f hz, (map_pow f z m).symm⟩

/-- A divisible subgroup of `H` lies in every subgroup `K` of finite index
`k` in `H`. Write `a = b ^ k!` with `b` in the divisible subgroup; some power
`b ^ d` with `0 < d ≤ k` lies in `K`, by the pigeonhole principle on the
cosets of `K ⊓ H` in `H`, and `d` divides `k!`. No normality is needed. -/
theorem HasAllRoots.le_of_relIndex_ne_zero {A K H : Subgroup G} (hA : HasAllRoots A)
    (hAH : A ≤ H) (hK : K.relIndex H ≠ 0) : A ≤ K := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := hA (K.relIndex H).factorial (Nat.factorial_pos _) a ha
  exact (Subgroup.mem_inf.mp (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd hK (hAH hb)
    fun m hm hle => Nat.dvd_factorial hm hle)).1

end Group

section TwistedSpace

variable {G : Type u} [Group G] {X : Type v}

/-- The centralizer of `g⁻¹ p g` is `g⁻¹ Z(p) g`. -/
theorem geometricTwist_centralizer_conj (B : TwistedSpace G X) (g : G) (p : X) :
    B.centralizer (B.conj g p) = (B.centralizer p).map (MulAut.conj g⁻¹).toMonoidHom := by
  ext x
  rw [geometricTwist_mem_map_conj_iff, inv_inv]
  change B.conj x (B.conj g p) = B.conj g p ↔ B.conj (g * x * g⁻¹) p = p
  rw [B.conj_mul, B.conj_mul]
  constructor
  · intro h
    rw [h, descent_conj_inv_conj]
  · intro h
    have h' := congrArg (B.conj g) h
    rwa [descent_conj_conj_inv] at h'

/-- Conjugation transports the torus part: if `C` is a torus part at `δ`,
then `g⁻¹ C g` is a torus part at `g⁻¹ δ g`. -/
theorem IsGeometricTorusPart.conj {B : TwistedSpace G X} {δ : X} {C : Subgroup G}
    (hC : IsGeometricTorusPart B δ C) (g : G) :
    IsGeometricTorusPart B (B.conj g δ) (C.map (MulAut.conj g⁻¹).toMonoidHom) := by
  have hf : Function.Injective (MulAut.conj g⁻¹).toMonoidHom := (MulAut.conj g⁻¹).injective
  rw [IsGeometricTorusPart, geometricTwist_centralizer_conj]
  refine ⟨Subgroup.map_mono hC.1, ?_, hC.2.2.map _⟩
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf]
  exact hC.2.1

/-- The torus part at a point is unique: each of two torus parts is
divisible and lies in the full centralizer, so it lies in the other, which
has finite index there. -/
theorem IsGeometricTorusPart.unique {B : TwistedSpace G X} {δ : X} {C C' : Subgroup G}
    (hC : IsGeometricTorusPart B δ C) (hC' : IsGeometricTorusPart B δ C') : C = C' :=
  le_antisymm (hC.2.2.le_of_relIndex_ne_zero hC.1 hC'.2.1)
    (hC'.2.2.le_of_relIndex_ne_zero hC'.1 hC.2.1)

/-- Inside a subgroup `D` centralizing `p`, the centralizer of `exp(Z) · p`
is the stabilizer of `Z`, by equivariance and injectivity of `exp`. -/
theorem geometricTwist_centralizer_inf_eq {𝔤 : Type l} [MulAction G 𝔤]
    (B : TwistedSpace G X) {exp : 𝔤 → G} {V : Set 𝔤} (hV : ∀ g : G, ∀ Z ∈ V, g • Z ∈ V)
    (hexp : ∀ g : G, ∀ Z ∈ V, exp (g • Z) = g * exp Z * g⁻¹) (hinj : Set.InjOn exp V)
    {Z : 𝔤} (hZ : Z ∈ V) {p : X} {D : Subgroup G} (hD : D ≤ B.centralizer p) :
    B.centralizer (B.left (exp Z) p) ⊓ D = MulAction.stabilizer G Z ⊓ D := by
  ext x
  simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  refine and_congr_left fun hxD => ?_
  have hxp : B.conj x p = p := hD hxD
  change B.conj x (B.left (exp Z) p) = B.left (exp Z) p ↔ x • Z = Z
  rw [descent_conj_exp B hexp hZ, hxp]
  constructor
  · intro h
    exact (inv_smul_eq_iff.mp (hinj (hV _ _ hZ) hZ ((B.left_bijective p).1 h))).symm
  · intro h
    rw [inv_smul_eq_iff.mpr h.symm]

/-- The conclusions of `GeometricTwistCentralizerStatement` for one pair
`(y, Z)`, with the local definitions unfolded. -/
theorem geometricTwistCentralizer_pair {𝔤 : Type l} [MulAction G 𝔤] {Γ : Type w} [Group Γ]
    [MulAction Γ 𝔤] (B : TwistedSpace G X) (η : X) (I N : Subgroup G) (exp : 𝔤 → G)
    (V : Set 𝔤) (Z₀ : 𝔤) (hNη : N ≤ B.centralizer η) (hidx : N.relIndex I ≠ 0)
    (hV : ∀ g : G, ∀ Z ∈ V, g • Z ∈ V)
    (hexp : ∀ g : G, ∀ Z ∈ V, exp (g • Z) = g * exp Z * g⁻¹) (hinj : Set.InjOn exp V)
    (hZ₀ : Z₀ ∈ V) (hreg : B.centralizer (B.left (exp Z₀) η) ≤ I)
    (hroots : HasAllRoots (MulAction.stabilizer G Z₀ ⊓ N))
    (y : G) (Z : 𝔤) (hZ : Z ∈ transportedClass Γ (lieOrbit N Z₀) y) :
    IsGeometricTorusPart B (descentPoint B exp η y Z)
        (B.centralizer (descentPoint B exp η y Z) ⊓ N.map (MulAut.conj y).toMonoidHom) ∧
      B.centralizer (descentPoint B exp η y Z) ⊓ N.map (MulAut.conj y).toMonoidHom =
        MulAction.stabilizer G Z ⊓ N.map (MulAut.conj y).toMonoidHom ∧
      ∀ δ' g, B.conj g δ' = descentPoint B exp η y Z → ∀ C, IsGeometricTorusPart B δ' C →
        C.map (MulAut.conj g⁻¹).toMonoidHom =
          B.centralizer (descentPoint B exp η y Z) ⊓ N.map (MulAut.conj y).toMonoidHom := by
  obtain ⟨-, n, hnN, hn⟩ := hZ
  obtain ⟨w, hw⟩ : ∃ w, w = y * n := ⟨_, rfl⟩
  have hZw : Z = w • Z₀ := by rw [hw, mul_smul, hn, smul_inv_smul]
  have hf : Function.Injective (MulAut.conj w).toMonoidHom := (MulAut.conj w).injective
  -- conjugating `N` by `y` or by `w = yn` gives the same subgroup
  have hD : N.map (MulAut.conj y).toMonoidHom = N.map (MulAut.conj w).toMonoidHom := by
    ext x
    rw [geometricTwist_mem_map_conj_iff, geometricTwist_mem_map_conj_iff, hw,
      show (y * n)⁻¹ * x * (y * n) = n⁻¹ * (y⁻¹ * x * y) * n by group]
    constructor
    · intro h
      exact N.mul_mem (N.mul_mem (N.inv_mem hnN) h) hnN
    · intro h
      have h' := N.mul_mem (N.mul_mem hnN h) (N.inv_mem hnN)
      rwa [show n * (n⁻¹ * (y⁻¹ * x * y) * n) * n⁻¹ = y⁻¹ * x * y by group] at h'
  -- the point of the pair is the conjugate of the base point by `w⁻¹`
  have hδ : descentPoint B exp η y Z = B.conj w⁻¹ (B.left (exp Z₀) η) := by
    show B.left (exp Z) (B.conj y⁻¹ η) = _
    rw [descent_conj_exp B hexp hZ₀, inv_inv, ← hZw, hw, mul_inv_rev, B.conj_mul,
      (hNη (N.inv_mem hnN) : B.conj n⁻¹ η = η)]
  have hcent : B.centralizer (descentPoint B exp η y Z) =
      (B.centralizer (B.left (exp Z₀) η)).map (MulAut.conj w).toMonoidHom := by
    rw [hδ, geometricTwist_centralizer_conj, inv_inv]
  have hstab : MulAction.stabilizer G Z =
      (MulAction.stabilizer G Z₀).map (MulAut.conj w).toMonoidHom := by
    rw [hZw]
    exact MulAction.stabilizer_smul_eq_stabilizer_map_conj w Z₀
  -- the base point
  have hbase := geometricTwist_centralizer_inf_eq B hV hexp hinj hZ₀ hNη
  have hidx₀ : (B.centralizer (B.left (exp Z₀) η) ⊓ N).relIndex
      (B.centralizer (B.left (exp Z₀) η)) ≠ 0 := by
    rw [Subgroup.inf_relIndex_left]
    exact mt (Subgroup.relIndex_eq_zero_of_le_right hreg) hidx
  -- transport by `w`
  have hmap : B.centralizer (descentPoint B exp η y Z) ⊓ N.map (MulAut.conj y).toMonoidHom =
      (B.centralizer (B.left (exp Z₀) η) ⊓ N).map (MulAut.conj w).toMonoidHom := by
    rw [hD, hcent, Subgroup.map_inf_eq _ _ _ hf]
  have hpart : IsGeometricTorusPart B (descentPoint B exp η y Z)
      (B.centralizer (descentPoint B exp η y Z) ⊓ N.map (MulAut.conj y).toMonoidHom) := by
    refine ⟨inf_le_left, ?_, ?_⟩
    · rw [hmap, hcent, Subgroup.relIndex_map_map_of_injective _ _ hf]
      exact hidx₀
    · rw [hmap, hbase]
      exact hroots.map _
  refine ⟨hpart, ?_, ?_⟩
  · rw [hmap, hbase, Subgroup.map_inf_eq _ _ _ hf, ← hstab, ← hD]
  · intro δ' g hg C hC
    have h := hC.conj g
    rw [hg] at h
    exact h.unique hpart

end TwistedSpace

theorem geometricTwistCentralizerStatement_holds :
    GeometricTwistCentralizerStatement.{u, v, w, l} := by
  intro G _ X 𝔤 _ Γ _ _ B η I N exp V Z₀ hNη _ hidx hV hexp hinj hZ₀ hreg hroots y Z hZ
  exact geometricTwistCentralizer_pair B η I N exp V Z₀ hNη hidx hV hexp hinj hZ₀ hreg
    hroots y Z hZ

end Langlands.Endoscopy.Weighted
