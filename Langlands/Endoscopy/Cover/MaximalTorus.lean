import Langlands.Endoscopy.Cover.TorusFunctor
import Langlands.Endoscopy.Cover.QuasiSplit

/-! # Lifting a maximal torus through the presentation of the group -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v r s

/-- The ordinary correspondence and bounded cochain lifting for one torus. -/
structure TorusInput {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    (ρ : Representation ℤ Γ M) {W : Type v} [Group W] [TopologicalSpace W]
    (q : W →ₜ* Γ) (T : Type r) [CommGroup T] [TopologicalSpace T] where
  llc : ordinaryCocycles ρ q →* (T →ₜ* ℂˣ)
  ordinary : IsOrdinaryTorusLLC ρ q llc
  lifting : BoundedCochainLifting ρ q

namespace TorusInput

variable {Γ M N Z : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup Z] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  {π : Representation ℤ Γ Z} {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
  {T U : Type r} [CommGroup T] [CommGroup U] [TopologicalSpace T] [TopologicalSpace U]
  (L : TorusInput ρ q T) (J : TorusInput τ q U)

/-- The evaluation cover on points. -/
abbrev Total := UniversalTorusCover ρ q L.llc L.ordinary
/-- The row of the torus cover. -/
abbrev row := universalTorusExtension ρ q L.llc L.ordinary L.lifting
/-- Centrality of the torus extension. -/
theorem central : L.row.inl.range ≤ Subgroup.center _ :=
  universalTorusCentral ρ q L.llc L.ordinary L.lifting
/-- Push the torus kernel to the group kernel via the map on cocharacters. -/
abbrev groupRow (p : Representation.IntertwiningMap ρ π) :=
  changeKernel L.row L.central (torusKernelHom p)
/-- The torus extension indexed by all pairs in Definition 2.1.9. -/
abbrev fullRow (f : Representation.IntertwiningMap τ ρ) :=
  familyExtension f q (MonoidHom.id _) L.llc L.ordinary L.lifting
/-- The covering homomorphism for a map of tori. -/
abbrev lift (f : Representation.IntertwiningMap τ ρ) (d : U →ₜ* T)
    (h : IsNaturalTorusLLC f q L.llc J.llc d) :=
  universalTorusMap f q L.llc J.llc d L.ordinary J.ordinary h

end TorusInput

section Diagram
variable {Γ M N A B Z : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  [AddCommGroup N] [AddCommGroup A] [AddCommGroup B] [AddCommGroup Z]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  {α : Representation ℤ Γ A} {β : Representation ℤ Γ B} {π : Representation ℤ Γ Z}
  {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
  {T U R S G : Type r} {H : Type s} [CommGroup T] [CommGroup U] [CommGroup R] [CommGroup S]
  [Group G] [Group H] [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace R]
  [TopologicalSpace S] [TopologicalSpace H]
  (P : TorusPresentation U H G T) (d : S →* G)
  (f : Representation.IntertwiningMap τ ρ) (c : Representation.IntertwiningMap ρ π)
  (p : Representation.IntertwiningMap β π) (L : TorusInput ρ q T) (J : TorusInput τ q U)
  (V : TorusInput α q R) (I : TorusInput β q S)

/-- Ordinary data for the preimage `R` of `S` in `H`. The inclusion `i` is
    oriented so that the projection to `T` restricts to `P.torusMap`. -/
structure PreimageTorus where
  i : U →ₜ* R
  r : R →ₜ* S
  j : R →ₜ* H
  t : R →ₜ* T
  quotient : IsOpenQuotientMap r
  exact : r.toMonoidHom.ker = i.toMonoidHom.range
  inclusion : ∀ x, P.row.rightHom (j x) = d (r x)
  projection : ∀ x, t x = P.torus (j x)
  relation : ∀ u, j (i u) = P.row.inl u⁻¹
  xi : Representation.IntertwiningMap τ α
  xr : Representation.IntertwiningMap α β
  xt : Representation.IntertwiningMap α ρ
  zero : ∀ n, xr (xi n) = 0
  sc : ∀ n, xt (xi n) = f n
  square : ∀ a, c (xt a) = p (xr a)
  natural_i : IsNaturalTorusLLC xi q V.llc J.llc i
  natural_r : IsNaturalTorusLLC xr q I.llc V.llc r
  natural_t : IsNaturalTorusLLC xt q L.llc V.llc t

variable (D : PreimageTorus P d f c p L J V I)
  (σ : U →* FamilyCover f q (MonoidHom.id _) L.llc L.ordinary)
  (hσ : (L.fullRow f).rightHom.comp σ = P.torusMap)

/-- The auxiliary torus maps to the full cover via the lifted presentation. -/
def preimageLift : V.Total →* P.CoverGroup (L.fullRow f) σ hσ :=
  (P.quotientMap (L.fullRow f) σ hσ).comp
    (pullbackLift _ _ ((toFamily f q (MonoidHom.id _) L.llc L.ordinary).toMonoidHom.comp
      (L.lift V D.xt D.t D.natural_t).toMonoidHom) (D.j.toMonoidHom.comp V.row.rightHom)
      (MonoidHom.ext fun x => D.projection (V.row.rightHom x)))

/-- The lift is cartesian and its value on the auxiliary torus is given by
    the explicit quotient formula. -/
def MaximalTorusLiftAt (h : ∀ n, c (f n) = 0)
    (hc : (P.extension (L.fullRow f) σ hσ).inl.range ≤ Subgroup.center _) : Prop :=
  let z := PontryaginDual.map (centralPair f c h)
  let E := P.extension (L.fullRow f) σ hσ
  ∃! g : CentralPushout I.row I.central (kernelToCenter (torusKernelHom p)) →ₜ*
      CentralPushout E hc (kernelToCenter z),
    CartesianCover (changeKernel E hc z) (I.groupRow p) d g.toMonoidHom ∧
    ∀ x, g (changeKernelMap I.row I.central (torusKernelHom p) (I.lift V D.xr D.r D.natural_r x)) =
      changeKernelMap E hc z (preimageLift P d f c p L J V I D σ hσ x)

end Diagram

/-- Construction 2.7.1 from the ordinary preimage diagram and the splitting
    of Construction 2.3.1 for the full family. -/
def MaximalTorusStatement : Prop :=
  ∀ {Γ M N A B Z : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup Z]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} {α : Representation ℤ Γ A}
    {β : Representation ℤ Γ B} {π : Representation ℤ Γ Z}
    {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {T U R S G : Type r} {H : Type s} [CommGroup T] [CommGroup U] [CommGroup R] [CommGroup S]
    [Group G] [Group H] [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace R]
    [TopologicalSpace S] [TopologicalSpace H] [TopologicalSpace G]
    [IsTopologicalGroup T] [IsTopologicalGroup R] [IsTopologicalGroup S] [IsTopologicalGroup H]
    [T2Space T] [T2Space R] [T2Space S] [T2Space H]
    [LocallyCompactSpace T] [LocallyCompactSpace R] [LocallyCompactSpace S] [LocallyCompactSpace H]
    (P : TorusPresentation U H G T) (d : S →* G)
    (f : Representation.IntertwiningMap τ ρ) (c : Representation.IntertwiningMap ρ π)
    (p : Representation.IntertwiningMap β π) (L : TorusInput ρ q T) (J : TorusInput τ q U)
    (V : TorusInput α q R) (I : TorusInput β q S)
    (D : PreimageTorus P d f c p L J V I)
    (σ : U →* FamilyCover f q (MonoidHom.id _) L.llc L.ordinary)
    (hσ : (L.fullRow f).rightHom.comp σ = P.torusMap)
    (h : ∀ n, c (f n) = 0)
    (hc : (P.extension (L.fullRow f) σ hσ).inl.range ≤ Subgroup.center _),
    TopologicalGroup.IsSES P.row.inl P.row.rightHom → Continuous P.torus →
    Continuous P.sectionHom → Continuous σ →
    (∀ u x, Circle.toUnits ((σ u).val.2 x) = J.llc (correctedCocycle f q (MonoidHom.id _) x) u) →
    MaximalTorusLiftAt P d f c p L J V I D σ hσ h hc

end Langlands.Endoscopy.Cover
