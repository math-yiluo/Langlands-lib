import Langlands.Endoscopy.Weighted.LieSplittingRestriction

/-! # Pulling back the orbit embedding for a restricted Lie splitting -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.LieSplitting.Restriction
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory
open PinnedTorus
set_option maxHeartbeats 1000000

variable {Γ S X A S₀ X₀ : Type*} [Group Γ] [TopologicalSpace Γ]
  [Group S] [MulDistribMulAction Γ S] [MulAction Γ X] [MulAction S X] [SMulDistribClass Γ S X]
  {x : MulAction.fixedPoints Γ X} [CommGroup A] [MulDistribMulAction Γ A]
  [Group S₀] [MulDistribMulAction Γ S₀] [MulAction Γ X₀] [MulAction S₀ X₀]
  [SMulDistribClass Γ S₀ X₀] {x₀ : MulAction.fixedPoints Γ X₀} {p : LieSplitting S x A}
  {U U₁ V J J₁ H Y : Type*} [CommGroup U] [CommGroup U₁] [CommGroup V]
  [Group J] [Group J₁] [Group H] [MulDistribMulAction Γ J] [MulDistribMulAction Γ J₁]
  [MulAction Γ Y] {B : TwistedSpace H Y} {π : J →* H} {π₁ : J₁ →* H}
  {C : TorusComplex Γ U V} {C₁ : TorusComplex Γ U₁ V} {f : C.Map C₁} {t : PinnedTorus C B π}
  {χ : LocallyConstantH1 Γ A →* ℂˣ} {z : ℂˣ}
  {D : Restriction p S₀ x₀} {R : t.CoverExtension f π₁} {i : OrbitEmbedding (p.orbit χ z) R.pinning}

/-- A group map lifting the orbit embedding on the smaller group, for
which the smaller torus is the full preimage of the larger one. -/
structure Pullback (D : Restriction p S₀ x₀) (R : t.CoverExtension f π₁)
    (i : OrbitEmbedding (p.orbit χ z) R.pinning) where
  k : S₀ →* J
  equiv : ∀ σ : Γ, ∀ g, k (σ • g) = σ • k g
  square : ∀ g, R.φ (k g) = i.incl (D.ι g)
  preimage : ∀ g u, R.φ g = R.sc u → ∃ v, t.sc v = g
  lc : ∀ z, IsLocallyConstant z → C.regular z

namespace Pullback
variable (P : Pullback D R i)

private theorem exists_point (a : isotropy S₀ x₀) : ∃ v, t.sc v = P.k a.val :=
  P.preimage _ _ ((P.square _).trans (i.restrict (D.stabilizer a)).symm)

def torus : D.Coordinates →* U where
  toFun a := (P.exists_point a).choose
  map_one' := t.sc_injective (by
    rw [(P.exists_point 1).choose_spec,map_one,Subgroup.coe_one,map_one])
  map_mul' a b := t.sc_injective (by
    change t.sc (P.exists_point ((a : isotropy S₀ x₀) * b)).choose = _
    erw [(P.exists_point _).choose_spec,map_mul t.sc,(P.exists_point a).choose_spec,
      (P.exists_point b).choose_spec,Subgroup.coe_mul,map_mul])

theorem restrict (a : isotropy S₀ x₀) : t.sc (P.torus a) = P.k a.val :=
  (P.exists_point a).choose_spec

theorem mapped (a : isotropy S₀ x₀) : f.f₀ (P.torus a) = i.j.incl (p.e (D.stabilizer a)) := by
  apply R.inj
  rw [R.torus,P.restrict,P.square]
  exact (i.restrict (D.stabilizer a)).symm

def kernel : KernelTorusMap D.Coordinates C where
  incl := P.torus
  equivariant σ a := by
    apply t.sc_injective
    change t.sc (P.torus (σ • (a : isotropy S₀ x₀))) = _
    erw [P.restrict,t.sc_equivariant,P.restrict]
    exact P.equiv _ _
  killed a := by
    erw [← R.same (C.d _),f.comm,P.mapped,i.j.killed]
  regular _ h := P.lc _ (h.comp _)

variable (χ₀ : LocallyConstantH1 Γ D.Coordinates →* ℂˣ) (z₀ : ℂˣ)

/-- Only the image of the smaller stabilizer is required to lift. -/
def embedding : OrbitEmbedding (D.splitting.orbit χ₀ z₀) t where
  incl := P.k
  equivariant := P.equiv
  j := P.kernel
  restrict := P.restrict

/-- The change of the Lie conjugator contributes exactly the torus
coordinate of the offset, whose differential is trivial. -/
def relativeMap : RelativeCoverMap (P.embedding χ₀ z₀) i f where
  φ := R.φ
  equiv := R.equiv
  torus u := by
    simp only [based,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,
      CoverExtension.pinning,map_mul,map_inv,R.torus]
  ambient σ := by
    simp only [PinnedTorus.basedWord,MulAut.conj_apply,CoverExtension.pinning,
      Function.comp_apply,map_mul,map_inv]
  inner σ := by
    change R.φ (MulAut.conj (P.k D.g) (P.k (D.n σ))) = MulAut.conj (i.incl p.g) (i.incl (p.n σ))
    simp only [MulAut.conj_apply,map_mul,map_inv,P.square,D.pin,D.word]
    group
  outerRoot _ := rfl
  innerRoot σ := by
    change f.f₀ (P.torus (D.root σ)) = _
    rw [P.mapped,show D.stabilizer (D.root σ) = p.r σ from Subtype.ext (D.coroot σ)]
  shift := i.j.incl (p.e D.u)
  discrepancy := by
    have h : R.sc (i.j.incl (p.e D.u)) = i.incl D.u.val := i.restrict D.u
    change R.φ t.g * (i.incl p.g)⁻¹ =
      (R.φ t.g * R.sc (i.j.incl (p.e D.u)) * (R.φ t.g)⁻¹) * R.φ (t.g * (P.k D.g)⁻¹)
    rw [h,map_mul,map_inv,P.square,D.pin,map_mul]
    group
  point := by rw [R.same,i.j.killed,mul_one]; rfl

end Pullback
end Langlands.Endoscopy.Weighted.LieSplitting.Restriction
